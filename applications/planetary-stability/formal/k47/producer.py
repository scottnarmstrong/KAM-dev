"""Build the independent Kepler-47 proposal tools for the native proof."""
from specialize import *
import subprocess as sp
from configure import generate

def main():
    generate(OUT/'generated')
    src=(FORMAL/'native/emit.cpp').read_text()
    src=sub(src,'"../../validate/driver.cpp"','"generated/driver.cpp"')
    src=sub(src,'N==27 && K==54 && P==66 && M==36 && EDGES==45',
                'N==12 && K==24 && P==66 && M==36 && EDGES==10')
    (OUT/'emit.cpp').write_text(src.replace('SS9P','K47P'))
    rust=(FORMAL/'native/propose.rs').read_text()
    rust=sub(rust,'const K: usize = 54;','const K: usize = 24;')
    rust=sub(rust,'const N: usize = 27;','const N: usize = 12;')
    rust=sub(rust,'0..45','0..10',2)
    (OUT/'propose.rs').write_text(rust.replace('SS9P','K47P').replace('SS9H','K47H'))
    for command in [
        'g++ -O3 -march=native -std=c++20 -Wall -Wextra -fno-math-errno -mprefer-vector-width=512 '
        '-Wno-unused-function -fwrapv -DSTATE_DEG=66 -DFRAME_DEG=36 emit.cpp -o emit',
        'rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C overflow-checks=yes '
        'propose.rs -o propose']:
        sp.run(command.split(),cwd=OUT,check=True)
    with (OUT/'producer.sha256').open('w') as f:
        sp.run(['sha256sum','emit','propose','emit.cpp','propose.rs','generated/sources.sha256'],
               stdout=f,cwd=OUT,check=True)
if __name__=='__main__':main()
