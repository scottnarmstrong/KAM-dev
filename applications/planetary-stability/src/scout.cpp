// Floating-point Jacobi Wisdom-Holman scout. Nothing from this program is a proof.
// Each entry consists of a value and optionally derivatives w.r.t. input columns.
// Solar and mutual forces are subtracted before a correction kick, which
// leaves all Jacobi positions fixed. The Kepler drift includes the interior mass.
#include <algorithm>
#include <cmath>
#include <cstring>
#include <cstdint>
#include <limits>
#include <stdexcept>
namespace {
constexpr int L=9;
template<int D> struct Body {
    alignas(64) double y[3][D];
    void fill(double x) {for(auto &u:y) for(double &v:u) v=x;}
    void add(const Body& a,double z){
        for(int k=0;k<3;k++) for(int j=0;j<D;j++) y[k][j]+=z*a.y[k][j];
    }
    void relative(const Body& a,const Body& b) {
        for(int k=0;k<3;k++) for(int j=0;j<D;j++) y[k][j]=a.y[k][j]-b.y[k][j];
    }
    // add multiples of d/|d|^3 and its differential to two rows
    void pair(Body& w, const Body& d,double ma,double mb) {
        const double x=d.y[0][0],z=d.y[1][0],p=d.y[2][0];
        const double r=x*x+z*z+p*p, ir=1./r, scale=ir*std::sqrt(ir);
        ma*=scale; mb*=scale;
        for(int k=0;k<3;k++) { y[k][0]+=ma*d.y[k][0];w.y[k][0]+=mb*d.y[k][0]; }
        for(int j=1;j<D;j++) {
            double c=(-3.*ir)*(x*d.y[0][j]+z*d.y[1][j]+p*d.y[2][j]);
            for(int k=0;k<3;k++){
                const double a=d.y[k][j]+d.y[k][0]*c;
                y[k][j]+=ma*a; w.y[k][j]+=mb*a;
            }
        }
    }
};
template<int D> struct Jac {
    using B=Body<D>;
    int n,m; double mu[L+1],mass[L],eta[L];
    B q[L],v[L];
    void start(int n0,int m0,const double *g,const double *u) {
        n=n0;m=m0;
        double cum=g[0];mu[0]=g[0];
        for(int i=0;i<n;++i){mu[i+1]=g[i+1]; cum+=g[i+1]; mass[i]=cum;eta[i]=g[i+1]/cum;}
        for(int t=0;t<2;t++) {
            B cen{};B* x=t?v:q;
            for(int i=0;i<n;i++) {
                x[i].fill(0);
                for(int k=0;k<3;k++){
                    for(int j=0;j<=m;j++) x[i].y[k][j]=*u++-cen.y[k][j];
                }
                cen.add(x[i],eta[i]);
            }
        }
    }
    void heliocentric(double* u,bool tangent) const{
        for(int t=0;t<2;t++) {
            B cen{};const B* x=t?v:q;
            for(int i=0;i<n;i++) {
                for(int k=0;k<3;k++){
                    for(int j=0;j<=(tangent?m:0);j++) *u++=x[i].y[k][j]+cen.y[k][j];
                }
                cen.add(x[i],eta[i]);
            }
        }
    }
    void kick(double dt) {
        B a[L+1]{},x[L+1]{},cen{},d;
        for(int i=0;i<n;i++){
            x[i+1]=cen; x[i+1].add(q[i],1); cen.add(q[i],eta[i]);
            for(int j=0;j<=i;j++) {
                d.relative(x[i+1],x[j]);
                a[i+1].pair(a[j],d,-mu[j],mu[i+1]);
            }
        }
        cen=a[0];
        for(int i=0;i<n;i++){
            d.relative(a[i+1],cen); cen.add(d,eta[i]);
            B dummy{};
            d.pair(dummy,q[i],mass[i],0.);
            v[i].add(d,dt);
        }
    }
    void drift(double dt){
        for(int i=0;i<n;i++) {
            auto &a=q[i].y;auto &b=v[i].y;
            double x[3],u[3],r2=0,v2=0,xv=0;
            for(int k=0;k<3;k++){
                x[k]=a[k][0];u[k]=b[k][0];
                r2+=x[k]*x[k];v2+=u[k]*u[k];xv+=x[k]*u[k];
            }
            const double gm=mass[i], r=std::sqrt(r2), ir=1./r, alpha=2.*ir-v2/gm;
            if (!(alpha>0)) throw std::runtime_error("unbound Kepler substep");
            const double su=std::sqrt(gm*alpha), freq=alpha*su, M=dt*freq;
            const double ar=r*alpha,ec=1-ar,es=xv*(su/gm);
            double X=M/ar, sn=0,cm=0,rr=0;
            for(int j=0;j<12;j++){
                double s=std::sin(X*.5),c=std::cos(X*.5);
                sn=2*s*c;cm=-2*s*s;
                rr=ar-ec*cm+es*sn;
                double change=((X-M)-ec*sn-es*cm)/rr;
                if(std::abs(change)<3.e-16*std::abs(X)) break;
                if(j==11) throw std::runtime_error("Kepler iteration");
                X-=change;
            }
            const double ia=1/alpha,iv=1/rr;
            const double f=cm/ar, g0=(sn-X)/freq,g=dt+g0, h=-su*sn*ir*iv, p=cm*iv;
            const double c=1+cm, lx=(ec*sn+es*c)*iv;
            for(int j=1;j<D;j++){
                double dr=0,dv=0,dw=0;
                for(int k=0;k<3;k++){
                    const double dx=a[k][j],du=b[k][j];
                    dr+=x[k]*dx; dv+=u[k]*du;dw+=x[k]*du+u[k]*dx;
                }
                const double lr=dr/r2,la=-2*ia*(ir*lr+dv/gm);
                const double dec=-ar*(lr+la),des=dw*(su/gm)+(.5*es)*la;
                const double dX=iv*(1.5*M*la+sn*dec+cm*des);
                const double lrad=iv*(-c*dec+sn*des)+lx*dX;
                const double df=-sn/ar*dX-f*(lr+la), dg=cm/freq*dX-1.5*g0*la;
                const double dh=-su*c*ir*iv*dX+h*(.5*la-lr-lrad),dp=-sn*iv*dX-p*lrad;
                for(int k=0;k<3;k++){
                    const double dx=a[k][j],du=b[k][j];
                    a[k][j]+=f*dx+g*du+df*x[k]+dg*u[k];
                    b[k][j]+=h*dx+p*du+dh*x[k]+dp*u[k];
                }
            }
            for(int k=0;k<3;k++){a[k][0]+=f*x[k]+g*u[k]; b[k][0]+=h*x[k]+p*u[k];}
        }
    }
    // Merged, symmetric kicks between neighboring steps.
    void advance(double dt,int ticks,int order){
        if(ticks==0) return;
        if(order==2) {
            kick(.5*dt);
            for(int i=0;i<ticks;i++){
                drift(dt); kick(i+1==ticks?.5*dt:dt);
            }
        } else {
            const double a=1.35120719195965763405*dt, b=dt-2*a;
            kick(.5*a);
            for(int i=0;i<ticks;i++){
                drift(a); kick((a+b)*.5);drift(b);kick((b+a)*.5);
                drift(a);kick(i+1==ticks?.5*a:a);
            }
        }
    }
};
template<int D> void run(int n,int m,const double *g,double *u,double dt,int ticks,int batches,int order,double *out) {
    Jac<D> J;
    J.start(n,m,g,u);
    for(int j=0;j<batches;j++) {
        J.advance(dt,ticks,order);J.heliocentric(out,true);out+=6*n*(m+1);
    }
    J.heliocentric(u,true);
}
}
extern "C" int evolve(int n,int m,const double *g,double *u,double dt,int ticks,int batches,int order,double *out) {
    if(n<=0||n>L||m<0||m>54||ticks<0||batches<1||!(order==2||order==4))return 1;
    try{
        if(!m) run<1>(n,m,g,u,dt,ticks,batches,order,out);
        else if(m<=7) run<8>(n,m,g,u,dt,ticks,batches,order,out);
        else if(m<=31) run<32>(n,m,g,u,dt,ticks,batches,order,out);
        else run<56>(n,m,g,u,dt,ticks,batches,order,out);
        return 0;
    } catch(...) {return 2;}
}
