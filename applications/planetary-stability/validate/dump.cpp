#define WITHOUT_MAIN
#include "driver.cpp"
// Dump individual accepted jets for independent exact or high precision tests.
static void real(Real x){CHECK(std::fwrite(&x.lo,16,1,stdout)==1&&std::fwrite(&x.hi,8,1,stdout)==1);}
static void mat(Mat x){CHECK(std::fwrite(&x,16,1,stdout)==1);}
int main(int argc,char** argv){
    CHECK(argc==3||argc==4);readback(argv[1]);
    Trial a;
    int skip=std::atoi(argv[2]);CHECK(skip>=0&&skip<=32000);
    for(int k=0;k<skip;k++){
        if(!step(a,2)){CHECK(step(a,3));CHECK(step(a,3));}
        current_step++;
    }
    int half=argc==4?std::atoi(argv[3]):0;CHECK(half>=0&&half<=2);
    if(half==2)CHECK(step(a,3));
    auto z=y;
    bool ok=step(a,half?3:2);
    std::printf("JET %d %d %d %d\n",P,M,LOGH,(int)ok);
    for(auto x:z.state.q)real(x);
    for(auto x:z.state.v)real(x);
    for(const auto& row:z.frame.f)for(auto x:row)mat(x);
    for(auto& d:orbit.x)for(auto x:d)real(x);
    for(auto& d:tangent.y)for(auto& r:d)for(auto x:r)mat(x);
    for(auto& d:orbit.edges){ for(auto x:d.s)real(x);for(auto x:d.w)real(x);}
    for(auto& r:gradient.jac){
        for(auto x:r.R)mat(x);
        for(auto& z:r.H)for(auto x:z)mat(x);
        for(auto& z:r.J)for(auto x:z)mat(x);
    }
    for(auto& coeff:gradient.A)for(auto& row:coeff)for(auto x:row)mat(x);
}
