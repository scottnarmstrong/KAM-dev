// Replay one year of the archived step data. The picture only uses positions.
#define WITHOUT_MAIN
#include "driver.cpp"

static void sample(){
    for(auto x:y.state.q){
        CHECK(std::fwrite(&x.lo,16,1,stdout)==1);
        CHECK(std::fwrite(&x.hi,8,1,stdout)==1);
    }
}
int main(int argc,char** argv){
    CHECK(argc==3);
    readback(argv[1]);
    Trial a;
    a.nodes.add(y.state,y.frame);
    sample();
    for(int i=0;i<STEPS;i++){
        CHECK(step(a,2));++current_step;
        sample();
    }
    checkpoint(argv[2]);
    CHECK(std::fflush(stdout)==0 && !std::ferror(stdout));
}
