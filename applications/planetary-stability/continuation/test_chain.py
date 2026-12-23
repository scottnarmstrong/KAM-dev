"""Short deterministic regression and rejection tests. Run from the project root."""
from chain import (Path,ROOT,FRAME,LONG,R,check,report,read,sha,prepare,provenance,
                   check_manifest,EXECUTABLE,transition,initial,checkpoint,fixed_read)
from extend import launch
from chain import DUAL,engine_check
from sections import repeat
from gain import sensitivity
import measure
import order,jacobi,near,correlated
from report import report as archived
from contextlib import redirect_stdout
import io,tempfile,shutil,unittest
from numpy.linalg import LinAlgError

class Chain(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory(dir=ROOT/'build',prefix='test-chain-')
        cls.p=Path(cls.tmp.name)
        cls.orig=ROOT/'results/test-main'
        cls.a,cls.b=cls.p/'plain',cls.p/'rebase'
        with redirect_stdout(io.StringIO()):
            launch(cls.orig/'t5.bin',1,cls.a,None,1,1)
            launch(cls.a/'t6.bin',1,cls.b,LONG,1,1,True)
        cls.paths=[cls.orig,cls.a,cls.b]
    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_equal_archived(self):
        for p,cut in [(self.orig,False),(ROOT/'audit/at5000',True)]:
            if not p.exists():continue
            f,info=fixed_read(p,cut)
            g,meta=read(p,cut)
            self.assertEqual(f,g)
            self.assertEqual(meta,dict(info,scheme='SS9'))
            old=archived([p],cut)
            new=report([p],prefix=cut)[0]
            for k in ('orbits','distances_AU','steps','years','half_steps'):
                self.assertEqual(new[k],old[k],k)
            self.assertEqual(new['uniform'],old['comparison'])
            self.assertEqual(new['comparison'],correlated.analyze([p],prefix=cut,rho=R(new['rho']))['comparison'])

    def test_observations(self):
        p=[self.orig]
        r=report(p)[0]
        for old,new in ((jacobi.jacobi,measure.jacobi),(order.separation,measure.separation),(near.near,measure.near)):
            a=old(p)
            a['files']=r['files']
            self.assertEqual(a,new(p,r))

    def test_join(self):
        r,raw,g,ops,end,Q=report(self.paths,rho=R('1e-30'))
        self.assertEqual(r['years'],7)
        self.assertTrue(g[1][0]['identical'])
        self.assertFalse(g[2][0]['identical'])
        self.assertIsNone(r['uniform'])
        self.assertGreater(g[2][0]['factor'],1)
        self.assertIsNotNone(sensitivity(self.paths,g,ops,end,Q,r['comparison'])['finite_difference'])
        with self.assertRaises(ArithmeticError):fixed_read(self.a,False)
        with self.assertRaises(ArithmeticError):prepare([self.orig,self.b])
        with self.assertRaises((ArithmeticError,FileNotFoundError)):prepare(self.paths,production=True)
        for folder in (self.a,self.b):
            self.assertIn(EXECUTABLE['SS9A'],check_manifest(folder/'source.sha256'))
            self.assertEqual(next(repeat(folder))['scheme'],'SS9A')

    def test_project_relative_paths(self):
        absolute=prepare(self.paths)
        relative=prepare([p.relative_to(ROOT) for p in self.paths])
        self.assertEqual(relative,absolute)
        self.assertTrue(all(path.is_absolute() for path in relative[1]))
        self.assertFalse(relative[0][-1][0]['identical'])

    def test_bad_checkpoint(self):
        old=checkpoint(self.a,6)
        new=bytearray(checkpoint(self.b,6))
        for k in (8,16,16+54*24-1):
            new[k]^=1
            with self.assertRaises(ArithmeticError):transition(old,bytes(new))
            new[k]^=1
        new[16+54*24:]=bytes(54*54*16)
        with self.assertRaises((ArithmeticError,LinAlgError)):transition(old,bytes(new))

    def test_dual(self):
        source=check_manifest(self.b/'source.sha256')
        log=(self.b/'timing.log').read_text()
        job={'engine':'dual'}
        self.assertEqual(engine_check(job,log,source,128),DUAL)
        for bad in (log*2,'',log.replace('127 prepared','126 prepared'),log.replace(' used','0 used')):
            with self.assertRaises(ArithmeticError):engine_check(job,bad,source,128)
        with self.assertRaises(ArithmeticError):engine_check(job,log,source-{DUAL},128)
        with self.assertRaises(ArithmeticError):engine_check({'engine':'serial'},log,source,128)

    def test_bad_logs(self):
        rows=(self.a/'run.log').read_text().splitlines()
        for row,col,v in ((0,0,'invalid'),(0,3,'49'),(1,1,'0'),(1,2,'900'),(1,4,'0' if rows[1].split()[4]!='0' else '1'),
                          (2,1,'0'),(3,1,str(64<<48)),(4,1,'1'),(-1,1,'0')):
            bad=rows.copy()
            z=bad[row].split()
            z[col]=v
            bad[row]=' '.join(z)
            (self.p/'run.log').write_text('\n'.join(bad)+'\n')
            with self.assertRaises(ArithmeticError):read(self.p)
        (self.p/'run.log').write_text('\n'.join(rows)+'\n\n')
        with self.assertRaises(ArithmeticError):read(self.p)

    def test_bad_annual(self):
        test=self.p/'copy'
        shutil.copytree(self.a,test)
        b=bytearray((test/'annual.bin').read_bytes())
        b[-1]^=1
        (test/'annual.bin').write_bytes(b)
        with self.assertRaises(ArithmeticError):report([self.orig,test])
        (test/'annual.bin').write_bytes(b+b'\0')
        with self.assertRaises(ArithmeticError):report([self.orig,test])

if __name__=='__main__':unittest.main()
