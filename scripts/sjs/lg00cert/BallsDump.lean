import KAM.LG00Cert.Data.Cert
import KAM.LG00Cert.Jet
/-! LG00-CERT generator (untrusted, compiled evaluation): every ball of the landed disc pass of the
literal jet on the certificate's domain, one line per slot: `re.num re.den im.num im.den r.num r.den`.
Run: `lake env lean scripts/sjs/lg00cert/BallsDump.lean > balls.txt`. -/
open KAM KAM.Certificate KAM.LG00Cert
def q2s (q : ℚ) : String := s!"{q.num} {q.den}"
def ballsDump : IO Unit := do
  match lg00Jet.prog.balls 2 lg00WH lg00Centre lg00Radius 30 with
  | some bs => for b in bs do IO.println s!"B {q2s b.1.re} {q2s b.1.im} {q2s b.2}"
  | none => IO.println "NONE"
#eval ballsDump
