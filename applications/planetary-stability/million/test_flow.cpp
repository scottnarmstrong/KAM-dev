// Check the differential without using any of the tangent formulas.
#define main survey_main
#include "survey.cpp"
#undef main

using Station = std::array<T,n>;
Station position(const Flow& a) {
    Station w{};
    for(int i=0;i<planets;i++)for(int k=0;k<3;k++){
        w[3*i+k]=a.q[i].x[k];w[3*i+k+27]=a.v[i].x[k];
    }
    return w;
}
void identity_frame(Flow& z){
    for(int i=0;i<planets;i++)for(int k=0;k<3;k++)for(int j=0;j<ld;j++){
        z.q[i].d[k].y[j]=(3*i+k==j);
        z.v[i].d[k].y[j]=(3*i+k+27==j);
    }
}
int main(int argc,char** argv){
    require(argc==2,"name the starting values");
    auto f=std::fopen(argv[1],"r"); require(f,"file");
    Flow z; z.start(f); std::fclose(f); identity_frame(z);
    for(int op=0;op<3;op++){
        auto evolve=[&](Flow& a){
            if(op==0)a.kick(0.25L);
            else if(op==1)a.drift(-0.25L);
            else a.step(0.25L);
        };
        auto direct=z;
        evolve(direct);
        T worst=0;
        for(int j=0;j<n;j++){
            auto sample=[&](T h){
                auto a=z;
                auto& b=j<27?a.q[j/3]:a.v[(j-27)/3];
                b.x[j%3]+=h;
                evolve(a);
                return position(a);
            };
            const T h=2.e-5L;
            auto p=sample(h),m=sample(-h),P=sample(2*h),M=sample(-2*h);
            for(int i=0;i<n;i++){
                double v=(i<27?direct.q[i/3]:direct.v[(i-27)/3]).d[i%3].y[j];
                T df=(8*(p[i]-m[i])-(P[i]-M[i]))/(12*h);
                worst=std::max(worst,std::abs(v-df));
            }
        }
        std::printf("map %d, all 2916 entries, largest fourth-order finite difference error %.7Lg\n",op,worst);
        require(worst<2.e-11L,"differential");
    }
    auto r=z;
    r.step(0.25L);r.step(-0.25L);
    auto a=position(z);auto b=position(r);
    for(int i=0;i<n;i++){
        require(std::abs(a[i]-b[i])<1e-16L,"reverse orbit");
        for(int j=0;j<n;j++){
            double v=(i<27?r.q[i/3]:r.v[(i-27)/3]).d[i%3].y[j];
            require(std::abs(v-(i==j))<2.e-14,"reverse differential");
        }
    }
    std::puts("time reversal passed");
}
