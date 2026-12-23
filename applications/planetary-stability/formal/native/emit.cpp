// Independent producer for Lean. No part of this executable is linked to Lean.
#define WITHOUT_MAIN
#include "../../validate/driver.cpp"
#include <bit>
static_assert(std::endian::native==std::endian::little);
static_assert(N==27 && K==54 && P==66 && M==36 && EDGES==45);

namespace {
std::vector<unsigned char> buffer;

void bytes(const void* ptr, size_t count){
    const auto* p=static_cast<const unsigned char*>(ptr);
    buffer.insert(buffer.end(),p,p+count);
}
void send(){
    CHECK(std::fwrite(buffer.data(),1,buffer.size(),stdout)==buffer.size());
    buffer.clear();
}
void put(Real z){bytes(&z.lo,16);bytes(&z.hi,8);}
void put(Mat z){bytes(&z,16);}
void node(){
    for(auto z:y.state.q)put(z);
    for(auto z:y.state.v)put(z);
    for(const auto& row:y.frame.f)for(auto z:row)put(z);
}
void piece(int e){
    buffer.push_back(e==2?2:1);
    for(int i=0;i<N;i++)for(auto& x:orbit.x)put(x[i]);
    for(int k=0;k<K;k++)for(int i=0;i<N;i++)for(auto& x:tangent.y)put(x[i][k]);
    for(const auto& d:orbit.edges)for(auto z:d.w)put(z);
    for(const auto& d:gradient.jac)for(const auto& r:d.J)for(auto z:r)put(z);
    node();
    send();
}
}

int main(int argc,char** argv){
    CHECK(argc==4);
    buffer.reserve(1300000);
    readback(argv[1]);
    const auto skip=!std::strcmp(argv[2],"0")?0:parse(argv[2]);
    const auto steps=parse(argv[3]);
    CHECK(skip<=32000 && steps<=32000);
    Trial a;
    for(u64 k=0;k<skip;k++){
        if(!step(a,2)){CHECK(step(a,3)); CHECK(step(a,3));}
        current_step++;
    }
    bytes("SS9P",4);
    bytes(&current_step,8);
    node();
    send();
    for(u64 k=0;k<steps;k++){
        if(step(a,2))piece(2);
        else{CHECK(step(a,3));piece(3);CHECK(step(a,3));piece(3);}
        current_step++;
    }
    buffer.push_back(0);
    bytes(&current_step,8);
    send();
    CHECK(std::fflush(stdout)==0 && !std::ferror(stdout));
}
