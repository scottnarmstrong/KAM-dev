// Diagnostic for one saved Taylor pilot interval. No enclosure or proof.
// watch.py supplies the unchanged declarations from pilot.cpp in a temporary directory.
#include "pilot-core.hpp"
#include <array>
#include <limits>

namespace {
using Scalar = long double;
using Row = std::array<Scalar,K>;
using Matrix = std::array<Row,K>;
Matrix right,omega,kinv,skew;
static_assert(ticks==4 && CARRY && N==6 && K==12);

Matrix read_matrix(){
    Matrix a;
    for(auto& row:a) for(auto& x:row)
        CHECK(std::scanf("%Lf",&x)==1 && std::isfinite(x));
    return a;
}

Matrix identity(){
    Matrix a{};
    for(int i=0;i<K;i++) a[i][i]=1;
    return a;
}

Matrix product(const Matrix& a,const Matrix& b){
    Matrix z{};
    for(int i=0;i<K;i++) for(int j=0;j<K;j++){
        Scalar x=0;
        for(int k=0;k<K;k++) x+=a[i][k]*b[k][j];
        z[i][j]=x;
    }
    return z;
}

// Each column of omega has three nonzero entries.
Matrix transpose_form(const Matrix& a){
    Matrix z;
    for(int j=0;j<K;j++){
        int k0=(j<N ? N : 0)+(j%2);
        for(int i=0;i<K;i++){
            Scalar x=0;
            for(int k=k0;k<k0+N;k+=2) x+=a[k][i]*omega[k][j];
            z[i][j]=x;
        }
    }
    return z;
}

Matrix inverse(Matrix a){
    Matrix v=identity();
    for(int j=0;j<K;j++){
        int k=j;
        for(int i=j+1;i<K;i++) if(std::abs(a[i][j])>std::abs(a[k][j])) k=i;
        std::swap(a[k],a[j]);
        std::swap(v[k],v[j]);
        Scalar p=a[j][j];
        CHECK(std::isfinite(p) && p!=0);
        for(int l=j+1;l<K;l++) a[j][l]/=p;
        for(int l=0;l<K;l++) v[j][l]/=p;
        for(int i=0;i<K;i++) if(i!=j){
            Scalar t=a[i][j];
            for(int l=j+1;l<K;l++) a[i][l]-=t*a[j][l];
            for(int l=0;l<K;l++) v[i][l]-=t*v[j][l];
        }
    }
    return v;
}

Scalar norm(const Matrix& a,const Matrix& b=Matrix{}){
    Scalar r=0;
    for(int i=0;i<K;i++){
        Scalar x=0;
        for(int j=0;j<K;j++) x+=std::abs(a[i][j]-b[i][j]);
        CHECK(std::isfinite(x));
        r=std::max(r,x);
    }
    return r;
}

struct Peak {
    Scalar value=-1;
    u64 tick=0;
    bool note(Scalar x){
        CHECK(std::isfinite(x));
        if(x<=value) return false;
        value=x;
        tick=current_step;
        return true;
    }
    void emit(const char* label) const{
        if(value>=0) std::printf("%s %.21Lg %" PRIu64 "\n",label,value,tick);
    }
};

struct Rows {
    std::array<Peak,K> maxima;
    Scalar record(const Matrix& a){
        Scalar z=0;
        for(int i=0;i<K;i++){
            Scalar x=0;
            for(auto v:a[i]) x+=std::abs(v);
            maxima[i].note(x);
            z=std::max(z,x);
        }
        return z;
    }
    void emit(const char* label) const{
        for(auto& m:maxima) m.emit(label);
    }
};

enum Mode {pilot,direct,form,both};
template<int s>
void inspect(Pilot& p,Mode mode,u64 start,u64 stop){
    Peak b,c,g,dc,delta,left,baseline,sym;
    Rows cr,gr;
    static Pilot bp,cp,gp;
    const Scalar denom=norm(skew);
    CHECK(denom>0);
    const auto t0=std::clock();
    for(u64 tick=ticks*start;tick<=ticks*stop;tick++){
        current_step=tick;
        if(tick>ticks*start) p.step<s>();
        if(mode==pilot) continue;
        Matrix x;
        for(int i=0;i<K;i++) for(int j=0;j<K;j++)
            x[i][j]=Scalar(p.fast.y[i/N][i%N][j])+p.carry[i/N][i%N][j];
        const Matrix y=product(x,right);
        if(b.note(norm(y))) bp=p;
        Matrix inv{},yt{},guess{};
        Scalar ci=0,gi=0;
        if(mode!=form){
            inv=inverse(y);
            ci=cr.record(inv);
            CHECK(ci>0);
            if(c.note(ci)) cp=p;
        }
        if(mode!=direct){
            yt=transpose_form(y);
            guess=product(kinv,yt);
            gi=gr.record(guess);
            if(g.note(gi)) gp=p;
        }
        if(mode==both){
            dc.note(std::abs(gi-ci)/ci);
            delta.note(norm(guess,inv)/ci);
            left.note(norm(product(guess,y),identity()));
            baseline.note(norm(product(inv,y),identity()));
            sym.note(norm(product(yt,y),skew)/denom);
        }
    }
    const double seconds=(std::clock()-t0)/double(CLOCKS_PER_SEC);
    std::printf("CPU %.6f %d\n",seconds,std::numeric_limits<Scalar>::digits);
    p.record(stop);
    b.emit("B");
    c.emit("C");
    g.emit("G");
    dc.emit("norm_gap");
    delta.emit("inverse_gap");
    left.emit("form_residual");
    baseline.emit("direct_residual");
    sym.emit("skew_gap");
    cr.emit("direct_row");
    gr.emit("form_row");
    // The following candidate records use the absolute quarter index, not years.
    if(mode!=pilot) bp.record(b.tick);
    if(mode==direct || mode==both) cp.record(c.tick);
    if(mode==form || mode==both) gp.record(g.tick);
}
}

int main(){
    int s,m;
    u64 start,stop;
    CHECK(std::scanf("%d %d %" SCNu64 " %" SCNu64,&s,&m,&start,&stop)==4);
    CHECK((s==1||s==-1) && m>=pilot && m<=both && start<stop && stop<=10000000000ULL);
    right=read_matrix();
    omega=read_matrix();
    kinv=read_matrix();
    skew=read_matrix();
    static Pilot p;
    p.read(stdin,start);
    p.record(start);
    if(s==1) inspect<1>(p,Mode(m),start,stop);
    else inspect<-1>(p,Mode(m),start,stop);
    CHECK(!std::ferror(stdout));
}
