// A single optional full-step prediction. All validations, retries, frame
// updates and outputs are still done in program order by the main thread.
#include <semaphore>
#include <thread>
#include <chrono>
#include <utility>
namespace {
struct Prediction {
    ss::Path input{};
    ss::Nominal orbit{};
    ss::Jacobian gradient{};
    u64 tick{};
    int p{},m{};
};
bool same_path(const ss::Path& a,const ss::Path& b) {
    for(int i=0;i<N;i++){
        if(a.q[i].hi!=b.q[i].hi || a.q[i].lo!=b.q[i].lo ||
           a.v[i].hi!=b.v[i].hi || a.v[i].lo!=b.v[i].lo)return false;
    }
    return true;
}
class Lookahead {
    Prediction slots[2]{};
    Prediction *active=&slots[0],*spare=&slots[1];
    std::binary_semaphore work{0},done{0};
    std::thread worker;
    bool stop=false,available=false,busy=false;
    u64 submitted=0,used=0,discarded=0;

    // The semaphore pair transfers exclusive access to *spare. Neither
    // pointer may change between work.release() and done.acquire().
    void run() {
        for(;;){
            work.acquire();
            if(stop)return;
            Prediction& p=*spare;
            current_step=p.tick;
            LOGH=2;
            shorten=true;
            p.orbit.build(p.input);
            p.gradient.build(p.orbit);
            p.p=pe;p.m=me;
            done.release();
        }
    }
public:
    void start(){worker=std::thread(&Lookahead::run,this);}
    Prediction& current(){return *active;}
    void prepare(int e,const ss::Path& path) {
        CHECK(e==2 || !available);
        if(available) {
            CHECK(!busy&&e==2&&LOGH==2&&shorten);
            CHECK(active->tick==current_step && same_path(path,active->input));
            pe=active->p;me=active->m;
            available=false;used++;
        }else{
            active->orbit.build(path);
            active->gradient.build(active->orbit);
        }
    }
    void submit(u64 finish) {
        CHECK(!busy&&!available);
        if(current_step+1>=finish)return;
        CHECK(LOGH==2&&shorten);
        spare->tick=current_step+1;
        active->orbit.advance(spare->input);
        busy=true;submitted++;
        work.release();
    }
    void collect(const ss::Path& path) {
        CHECK(!available);
        if(!busy)return;
        done.acquire();
        busy=false;
        if(spare->tick==current_step && same_path(path,spare->input)){
            std::swap(active,spare);
            available=true;
        }else{
            // A retry or a split can yield a different endpoint. The worker's
            // prediction then has no use, even if its own checks succeeded.
            discarded++;
        }
    }
    void finish() {
        CHECK(!busy&&!available&&used+discarded==submitted);
        stop=true;work.release();worker.join();
        std::fprintf(stderr,"DUAL %llu prepared %llu used %llu discarded\n",
                      (unsigned long long)submitted,(unsigned long long)used,(unsigned long long)discarded);
    }
};
}
