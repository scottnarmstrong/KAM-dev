// More numerical diagnostics. Each call consumes a read-only sample.
// The coordinates of the frame and the physical flow are never changed.
struct Geometric {
    static constexpr int count=64;
    FILE *ranges,*extremes,*turns;
    struct Side {
        double block[count],when[count],all[count];
        Sample* best;
        void init(){
            best=new Sample[count];
            for(int i=0;i<count;++i) all[i]=block[i]=-std::numeric_limits<double>::infinity();
        }
        void add(int j,double value,const Sample& u){
            if(value>block[j]){
                block[j]=value;
                when[j]=u.tick;
                if(value>all[j]){
                    all[j]=value;
                    best[j]=u;
                }
            }
        }
        void store(FILE* f){
            put(f,block,count);
            put(f,when,count);
            for(double& b:block)b=-std::numeric_limits<double>::infinity();
        }
        void finish(FILE* out){
            for(int i=0;i<count;i++)best[i].save(out);
            delete[] best;
        }
    };
    Side bottom,top;
    double previous=0;
    int passed=0;
    explicit Geometric(const std::string& path){
        ranges=output(path,"ranges.f64");
        extremes=output(path,"critical.f64");
        turns=output(path,"switches.f64");
        bottom.init();
        top.init();
    }
    void add(int j,double x,const Sample& u){
        require(std::isfinite(x),"nonfinite observable");
        bottom.add(j,-x,u);
        top.add(j,x,u);
    }
    void inspect(const Sample& u,const Flow& z){
        const auto x=u.x;
        double r[planets]{};
        for(int i=0;i<planets;i++){
            double d=0,v=0,w=0;
            for(int k=0;k<3;k++){
                const auto a=double(z.q[i].x[k]), b=double(z.v[i].x[k]);
                r[i]+=x[3*i+k]*x[3*i+k];
                d+=a*a; v+=b*b; w+=a*b;
            }
            const double R=std::sqrt(d),gm=double(z.mass[i]),b=2/R-v/gm;
            // Jacobi inverse semimajor axis b, e cos(E) and e sin(E).
            const double c=1-b*R, s=w*std::sqrt(b/gm);
            require(b>0,"nonelliptic elements");
            add(i,std::sqrt(r[i]),u);
            add(45+i,1/b,u);
            add(54+i,std::sqrt(c*c+s*s),u);
        }
        int j=9;
        for(int i=0;i<planets;i++)for(int l=i+1;l<planets;l++){
            double s=0;
            for(int k=0;k<3;k++){
                double d=x[3*i+k]-x[3*l+k];s+=d*d;
            }
            add(j++,std::sqrt(s),u);
        }
        double sign=r[8]-r[7];
        require(sign!=0,"unresolved zero of the sampled order");
        add(63,sign,u);
        if(sign*previous<0){
            ++passed;
            double entry[]={u.tick,previous,sign};
            put(turns,entry,3);
        }
        previous=sign;
    }
    void flush(double tick){
        double entry[]={tick,double(passed)};
        put(ranges,entry,2);
        bottom.store(ranges);
        top.store(ranges);
        passed=0;
    }
    void finish(){
        bottom.finish(extremes);
        top.finish(extremes);
        for(auto f:{extremes,ranges,turns})require(!std::fclose(f),"close auxiliary output");
    }
};
