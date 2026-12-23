// The list of years and the new file are only read by these functions.
// A piece consists of time (base tick), local exponent, followed by the
// three coordinates of Pluto minus Neptune, ordered by polynomial degree.
std::vector<int> wanted;
std::FILE* pieces;
void trace_init() {
    char* s=std::getenv("SS9_YEARS");
    CHECK(s);
    while(*s){
        char* p;
        long z=std::strtol(s,&p,10); CHECK(p!=s&&z>=0&&z<=10000000);
        wanted.push_back(int(z)); s=p;
        if(*s) {CHECK(*s==',');++s;}
    }
    CHECK(wanted.size()>0);
    char* f=std::getenv("SS9_PIECES");CHECK(f);
    pieces=std::fopen(f,"wbx");CHECK(pieces);
}
void trace_piece(int e) {
    if(std::find(wanted.begin(),wanted.end(),int(current_step/STEPS))==wanted.end())return;
    u64 data[2]={current_step,u64(e)};
    CHECK(std::fwrite(data,8,2,pieces)==2);
    for(const auto& r:orbit.x)for(int c=0;c<3;c++){
        Real d=r[24+c]-r[21+c];
        CHECK(std::fwrite(&d.lo,16,1,pieces)==1&&std::fwrite(&d.hi,8,1,pieces)==1);
    }
}
