import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorPhysicalCoarea
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # A physical inverse chart at a transverse cut -/
noncomputable section
open Function Set
open scoped ContDiff Topology
namespace HearingTetrahedra.Wave.RowEvaluation

private theorem mirrorFrame_invariants (a b c d e g r : ℝ) (hd : d ≠ 0)
    (hd2 : d^2=b^2+c^2) (had : a^2+d^2=1) :
    let q := a*e+d*r
    let h := b*e+(c/d)*g+(-a*b/d)*r
    let u := c*e+(-b/d)*g+(-a*c/d)*r
    q^2+h^2+u^2 = e^2+g^2+r^2 ∧ a*q+b*h+c*u = e := by
  dsimp only
  constructor
  · calc
      _ = (a*e+d*r)^2+(b^2+c^2)*(e-a*r/d)^2+(b^2+c^2)*g^2/d^2 := by
        field_simp [hd]
        ring
      _ = (a^2+d^2)*(e^2+r^2)+g^2 := by
        rw [← hd2]
        field_simp [hd]
        ring
      _ = _ := by rw [had]; ring
  · calc
      _ = (a^2+(b^2+c^2))*e + a*(d^2-(b^2+c^2))*r/d := by
        field_simp [hd]
        ring
      _ = _ := by rw [← hd2, had]; ring

/-- On the physical matching locus the horizontal ordinates vanish; the two longitudinal
cosines coincide and the full coarea divisor has constant slope. -/
theorem mirrorMatch_closed (a b c d u : ℝ) (v : MirrorTriple) (hd : d ≠ 0) (hb : 0 < b)
    (hbc : d^2=b^2+c^2) (had : a^2+d^2=1)
    (hp : 0 ≤ 1-v 0^2-v 1^2) (hm : 0 ≤ 1-v 0^2-v 2^2)
    (hqp : 0 < mirrorQ a d 1 v) (hqm : 0 < mirrorQ a d 2 v)
    (hc : mirrorMatch a b c d v = ![0,0,u]) :
    mirrorH a b c d 1 v = 0 ∧ mirrorH a (-b) c d 2 v = 0 ∧
      mirrorQ a d 1 v = Real.sqrt (1-u^2) ∧ mirrorQ a d 2 v = Real.sqrt (1-u^2) ∧
      mirrorSlope a b c d v = 2*b := by
  have he := congrFun hc 0
  have hu := congrFun hc 1
  have ht := congrFun hc 2
  simp only [mirrorMatch, Matrix.cons_val] at he hu ht
  have hh := sub_eq_zero.mp he
  have hv := sub_eq_zero.mp hu
  have ip := mirrorFrame_invariants a b c d (v 0) (v 1) (mirrorRad 1 v) hd hbc had
  have im := mirrorFrame_invariants a (-b) c d (v 0) (v 2) (mirrorRad 2 v) hd (by simpa using hbc) had
  change mirrorQ a d 1 v ^ 2 + mirrorH a b c d 1 v ^ 2 + mirrorU a b c d 1 v ^ 2 =
    v 0 ^ 2 + v 1 ^ 2 + mirrorRad 1 v ^ 2 ∧
    a*mirrorQ a d 1 v + b*mirrorH a b c d 1 v + c*mirrorU a b c d 1 v = v 0 at ip
  change mirrorQ a d 2 v ^ 2 + mirrorH a (-b) c d 2 v ^ 2 + mirrorU a (-b) c d 2 v ^ 2 =
    v 0 ^ 2 + v 2 ^ 2 + mirrorRad 2 v ^ 2 ∧
    a*mirrorQ a d 2 v + (-b)*mirrorH a (-b) c d 2 v + c*mirrorU a (-b) c d 2 v = v 0 at im
  have rp : mirrorRad 1 v^2 = 1-v 0^2-v 1^2 := Real.sq_sqrt hp
  have rm : mirrorRad 2 v^2 = 1-v 0^2-v 2^2 := Real.sq_sqrt hm
  obtain ⟨ip, ep⟩ := ip
  obtain ⟨im, em⟩ := im
  rw [rp, hh, hv] at ip
  rw [rm] at im
  have hsq : mirrorQ a d 1 v ^ 2 = mirrorQ a d 2 v ^ 2 := by linarith
  have eq : mirrorQ a d 1 v = mirrorQ a d 2 v := by
    calc
      mirrorQ a d 1 v = Real.sqrt (mirrorQ a d 1 v ^ 2) := (Real.sqrt_sq hqp.le).symm
      _ = Real.sqrt (mirrorQ a d 2 v ^ 2) := congrArg Real.sqrt hsq
      _ = _ := Real.sqrt_sq hqm.le
  rw [eq, hh, hv] at ep
  have hzero : b * mirrorH a (-b) c d 2 v = 0 := by linarith
  have hez := (mul_eq_zero.mp hzero).resolve_left hb.ne'
  have huv : mirrorU a (-b) c d 2 v = u := hv.symm.trans ht
  rw [hez, huv] at im
  have sq : 1-u^2 = mirrorQ a d 2 v^2 := by linarith
  have hroot : Real.sqrt (1-u^2) = mirrorQ a d 2 v := by rw [sq, Real.sqrt_sq hqm.le]
  refine ⟨hh.trans hez, hez, eq.trans hroot.symm, hroot.symm, ?_⟩
  simp [mirrorSlope, hh, hez]
  ring

end HearingTetrahedra.Wave.RowEvaluation
