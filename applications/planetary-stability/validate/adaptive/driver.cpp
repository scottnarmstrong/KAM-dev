#include "vertices.hpp"
#include <charconv>
#include <ctime>
#include <string>
#include <cerrno>
#include <vector>
#include <cstdio>
using namespace ss;
namespace {
Nominal orbit;
Jacobian gradient;
Tangent tangent;
struct Phase {
    Path state;
    Frame frame;
};
struct Trial {
    Bounds bounds;
    Nodes nodes;
    u64 accepted=0,halves=0;
};
Phase y;
// These side records are used to enclose additional observables. They never
// supply an initial state or affect the time step or acceptance decisions.
#ifdef KEEP_ANNUAL
std::FILE* annual;
void snapshot(){
    i64 z[K+1];z[0]=i64(current_step/STEPS);
    for(int i=0;i<N;i++){
        CHECK(within(y.state.q[i],64)&&within(y.state.v[i],1));
        z[1+i]=i64(narrow(y.state.q[i])>>40);
        z[1+N+i]=i64(narrow(y.state.v[i])>>40);
    }
    CHECK(std::fwrite(z,sizeof(i64),K+1,annual)==K+1);
}
#endif
void init(const char* path) {
    auto* f=std::fopen(path,"r"); CHECK(f);
    for(auto& row:y.frame.f)for(auto& x:row){
        i64 d;CHECK(std::fscanf(f,"%" SCNd64,&d)==1);
        x=i128(d)*(i128(1)<<36);
    }
    char c;CHECK(std::fscanf(f," %c",&c)==EOF&&!std::ferror(f));CHECK(!std::fclose(f));
}
void readback(const char* path) {
    auto* f=std::fopen(path,"rb");CHECK(f);
    u64 info[2];CHECK(std::fread(info,8,2,f)==2&&info[0]==0x3130395353ULL);
    current_step=info[1];
    CHECK(current_step%STEPS==0&&current_step<=1280000000ULL);
    for(auto& z:y.state.q)CHECK(std::fread(&z.lo,16,1,f)==1&&std::fread(&z.hi,8,1,f)==1);
    for(auto& z:y.state.v)CHECK(std::fread(&z.lo,16,1,f)==1&&std::fread(&z.hi,8,1,f)==1);
    for(auto& row:y.frame.f)for(auto& z:row)CHECK(std::fread(&z,16,1,f)==1);
    CHECK(std::fgetc(f)==EOF&&!std::ferror(f));CHECK(!std::fclose(f));
}
void checkpoint(const char* prefix) {
    std::string name=std::string(prefix)+"/t"+std::to_string(current_step/STEPS)+".bin";
    std::string tmp=name+".partial";
    auto* f=std::fopen(tmp.c_str(),"wb");CHECK(f);
    u64 info[2]={0x3130395353ULL,current_step};CHECK(std::fwrite(info,8,2,f)==2);
    for(auto z:y.state.q)CHECK(std::fwrite(&z.lo,16,1,f)==1&&std::fwrite(&z.hi,8,1,f)==1);
    for(auto z:y.state.v)CHECK(std::fwrite(&z.lo,16,1,f)==1&&std::fwrite(&z.hi,8,1,f)==1);
    for(auto& row:y.frame.f)for(auto z:row)CHECK(std::fwrite(&z,16,1,f)==1);
    CHECK(!std::ferror(f)&&!std::fclose(f));CHECK(!std::rename(tmp.c_str(),name.c_str()));
}
int log2bound(Mat x){CHECK(x>=0);u64 h=u128(x)>>64,l=x;
    return h?128-__builtin_clzll(h)-96:l?64-__builtin_clzll(l)-96:-500;
}
int log2bound(Real x){CHECK(x.hi==0&&x.lo<(u128(1)<<127));return log2bound(i128(x.lo))-64;}
void report(u64 start,const Trial& a){
    auto &b=a.bounds; auto& n=a.nodes;
    std::printf("BLOCK %llu %llu %llu %llu %llu %llu %llu\n",
       (unsigned long long)start,(unsigned long long)current_step,(unsigned long long)a.accepted,(unsigned long long)a.halves,
       (unsigned long long)n.B,(unsigned long long)n.C,(unsigned long long)n.E);
    std::printf("SQUARE");
    for(int l=0;l<EDGES;l++){
        auto lo=narrow(b.lower[l])>>48,hi=narrow(b.upper[l])>>48;
        CHECK(lo>0&&hi<(i128(1)<<63));std::printf(" %" PRId64 " %" PRId64,i64(lo),i64(hi));
    }
    std::printf("\nNODES");
    for(int l=0;l<elements_n;l++)std::printf(" %" PRId64 " %" PRId64,n.mn[l],n.mx[l]);
    std::printf("\nTAIL");
    for(const auto& r:b.r)
        std::printf(" %d %d %d %d %d %d %d",log2bound(r.s),log2bound(r.w),log2bound(r.g),log2bound(r.r),log2bound(r.wd),log2bound(r.h),log2bound(r.j));
    std::printf(" %d %d %d\n",log2bound(b.r[0].t),log2bound(b.r[0].yj),log2bound(b.r[0].aj));
    CHECK(!std::ferror(stdout)&&std::fflush(stdout)==0);
}
u64 fallbacks=0,attempts=0,npe=0,nme=0;
bool step(Trial& a,int e) {
    attempts++;
    shorten=true;
    CHECK(e==2||e==3);LOGH=e;
    orbit.build(y.state);gradient.build(orbit);tangent.build(orbit,gradient,y.frame);
    auto next=a.bounds;
    bool ok=next.add(orbit,gradient,tangent);
    if(!ok && pe<P){
        fallbacks++;
        shorten=false;
        orbit.build(y.state);gradient.build(orbit);tangent.build(orbit,gradient,y.frame);
        next=a.bounds;
        ok=next.add(orbit,gradient,tangent);
    }
    if(!ok){
        if(e==3)next.display();
        return false;
    }
    npe+=pe;nme+=me;
    a.bounds=next;
    orbit.advance(y.state);tangent.advance(y.frame);a.nodes.add(y.state,y.frame);
    a.accepted++;a.halves+=(e==3);
    return true;
}
u64 parse(const char* s) {
    u64 v;auto end=s+std::strlen(s);
    auto r=std::from_chars(s,end,v);
    CHECK(r.ec==std::errc{}&&r.ptr==end&&v>0);return v;
}
}
#ifndef WITHOUT_MAIN
int main(int argc,char** argv){
    if(argc!=6&&argc!=7) {
        std::fprintf(stderr,"Usage: run-ss9 FRAME YEAR_COUNT REPORT_YEARS SAVE_YEARS OUTPUT_DIR [START_BIN]\n");
        return 2;
    }
    init(argv[1]); if(argc==7)readback(argv[6]);
    auto duration=parse(argv[2]),reportYears=parse(argv[3]),saveYears=parse(argv[4]);
    CHECK(duration<=10000000&&reportYears<=duration&&saveYears%reportYears==0&&saveYears<=10000000);
    auto start=current_step,finish=start+duration*STEPS;
    CHECK(finish<=1280000000ULL);
    std::printf("SS9A 1 %d %d %d %" PRIu64 " %" PRIu64 "\n",STEPS,P,M,start,finish);
    checkpoint(argv[5]);
#ifdef KEEP_ANNUAL
    annual=std::fopen((std::string(argv[5])+"/annual.bin").c_str(),"wb");CHECK(annual);
    snapshot();
#endif
    auto t=std::clock();
    for(u64 s=start;s<finish;s+=reportYears*STEPS){
        CHECK(current_step==s);
        Trial a;a.nodes.add(y.state,y.frame);
        const auto limit=std::min(s+STEPS*reportYears,finish);
        while(current_step<limit){
            if(!step(a,2)){
                CHECK(step(a,3)); CHECK(step(a,3));
            }
            ++current_step;
#ifdef KEEP_ANNUAL
            if(current_step%STEPS==0)snapshot();
#endif
        }
        CHECK(a.accepted==current_step-s+a.halves/2&&!(a.halves%2));
#ifdef KEEP_ANNUAL
        CHECK(!std::fflush(annual));
#endif
        report(s,a);
        if((current_step-start)%(saveYears*STEPS)==0||current_step==finish)checkpoint(argv[5]);
        auto sec=(std::clock()-t)/double(CLOCKS_PER_SEC);
        std::fprintf(stderr,"%" PRIu64 " years | F %.4f P %.5g err %.2g | %" PRIu64 " half steps | %.2f s %.4f ms/tick\n",
          current_step/STEPS,a.nodes.B*0x1p-48,a.nodes.C*0x1p-29,a.nodes.E*0x1p-48,a.halves,sec,1000*sec/(current_step-start));
    }
#ifdef KEEP_ANNUAL
    CHECK(!std::ferror(annual)&&!std::fclose(annual));
#endif
    std::fprintf(stderr,"ADAPT %llu retries in %llu attempts | P %.3f M %.3f\n",
       (unsigned long long)fallbacks,(unsigned long long)attempts,double(npe)/(duration*STEPS),double(nme)/(duration*STEPS));
    std::printf("END %" PRIu64 "\n",current_step);
    CHECK(!std::ferror(stdout)&&std::fflush(stdout)==0);
}
#endif
