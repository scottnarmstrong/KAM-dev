"""Quick independent checks of the data, enclosures and failure paths."""
from report import *
import unittest, tempfile
import long, ellipse_bounds

ARCH=HERE/'results/250'
class CheckK47(unittest.TestCase):
    def test_table(self):
        # Independent Jacobi elements in Orosz et al. (2019), Table 8.
        a=[.08144243202775878,.2877434527504005,.6992154891162726,.9638218771090775]
        e=[.02877193854136767,.02095514505946130,.02416231575331903,.04371716413425727]
        inc=[89.61321083430335,89.75235828571519,90.39477337702283,90.19249877520613]
        for k,r in enumerate(elements()):
            for x,y in [(a[k],r['a']),(e[k],r['e']),(inc[k],r['i'])]:
                self.assertAlmostEqual(x,y,delta=2e-13)
        for row in [vectors(1),vectors(4)]:
            for column in zip(*row):
                self.assertLess(abs(sum(x*y for x,y in zip(mass,column)))/sum(mass),R('1e-17'))

    def test_archive(self):
        out=run(ARCH/'run',ARCH/'input.txt',R('1e-23'))
        self.assertEqual(out['years'],250)
        self.assertEqual(out['steps'],256000)
        self.assertEqual(json.loads(json.dumps(out,default=str)),json.loads((ARCH/'report/exact.json').read_text()))
        self.assertEqual([x['positive_ray_crossings'] for x in out['orbits'].values()],[12259,1902,490,302])
        self.assertGreater(min(r[0] for name,r in out['distances_AU'].items()
                               if name[0].islower() and name[-1].islower()),R('.205'))
        chain=long.analyze([ARCH],R('1e-23'))
        for key in ('years','steps','orbits','distances_AU','half_steps'):
            self.assertEqual(out[key],chain[key])
        self.assertRaises(ArithmeticError,long.propagate,chain['segments'],R('1e-13'))

    def test_ellipses(self):
        data=run(ARCH/'run',ARCH/'input.txt',R('1e-23'))
        out=ellipse_bounds.note(data)
        self.assertEqual(len(out['minimum_separation_AU']),10)
        self.assertEqual(json.loads(json.dumps(out,default=str)),
            json.loads((HERE/'results/ellipses250/exact.json').read_text()))
        data['orbits']['c']['eccentricity_max']=R(1,2)
        self.assertRaises(ArithmeticError,ellipse_bounds.shells,data)
        data['orbits']['c']['eccentricity_max']=R(1)
        self.assertRaises(ArithmeticError,ellipse_bounds.shells,data)

    def test_transition(self):
        c=checkpoint(ARCH/'run',250)
        self.assertEqual(long.join(c,c)['bound'],1)
        self.assertRaises(ArithmeticError,long.join,c,checkpoint(ARCH/'run',249))
        bad=bytearray(c);bad[37]^=2
        self.assertRaises(ArithmeticError,long.join,c,bytes(bad))
        doubled=c[:long.STATE]+b''.join((2*v).to_bytes(16,'little',signed=True)
                                         for row in long.matrix(c) for v in row)
        fac=long.join(c,doubled)['bound']
        self.assertGreaterEqual(fac,R(1,2))
        self.assertLess(fac,R('0.500000001'))

    def test_reject(self):
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'run.log'
            lines=(ARCH/'run/run.log').read_text().splitlines()
            for row,field,new in [(0,0,'SS9'),(0,2,'128'),(1,1,'512'),(1,3,'1023'),
                                  (1,7,str(2**50)),(2,1,'1'),(4,1,'5000'),(5,1,'-30'),(-1,1,'0')]:
                bad=lines[:]
                fields=bad[row].split()
                fields[field]=new
                bad[row]=' '.join(fields)
                f.write_text('\n'.join(bad)+'\n')
                self.assertRaises(ArithmeticError,read,f)
            f.write_text('\n'.join(lines[:-1])+'\n')
            self.assertRaises(ArithmeticError,read,f)

if __name__=='__main__':unittest.main()
