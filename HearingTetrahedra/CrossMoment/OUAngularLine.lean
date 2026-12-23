import HearingTetrahedra.CrossMoment.OUPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Line jets of a nonintegral angular mode on the slit plane

The angular factor is the imaginary part of the principal power. The
exponent need not be integral. The angular and radial derivatives are taken
on affine lines; nothing is asserted at the apex or branch cut.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUAngularLine
open Complex Polynomial Filter
open scoped Topology Polynomial

/-- A two-jet together with differentiability near its base point. -/
structure LineJet (f : ℝ → ℝ) (t a b : ℝ) : Prop where
  nearby : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s
  first : HasDerivAt f a t
  second : HasDerivAt (deriv f) b t

/-- Multiplication of two-jets, including the cross term. -/
theorem LineJet.mul {f g : ℝ → ℝ} {t a b c d : ℝ} (hf : LineJet f t a b)
    (hg : LineJet g t c d) : LineJet (fun s => f s*g s) t
      (a*g t+f t*c) (b*g t+2*a*c+f t*d) := by
  refine ⟨?_,hf.first.mul hg.first,?_⟩
  · filter_upwards [hf.nearby,hg.nearby] with s hs ht using hs.mul ht
  · have e : deriv (fun s => f s*g s) =ᶠ[𝓝 t] fun s => deriv f s*g s+f s*deriv g s := by
      filter_upwards [hf.nearby,hg.nearby] with s hs ht using (hs.hasDerivAt.mul ht.hasDerivAt).deriv
    have h := ((hf.second.mul hg.first).add (hf.first.mul hg.second)).congr_of_eventuallyEq e
    refine h.congr_deriv ?_
    rw [hf.first.deriv,hg.first.deriv]
    ring

def zline (z v : ℂ) (t : ℝ) : ℂ := z+(t:ℂ)*v
def A (m z : ℂ) : ℝ := (z^m).im
def A1 (m z v : ℂ) : ℝ := (m*z^(m-1)*v).im
def A2 (m z v : ℂ) : ℝ := (m*(m-1)*z^((m-1)-1)*v^2).im

private theorem zline_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (zline z v) v t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) (1:ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h := (ht.mul_const v).const_add z
  rw [one_mul] at h
  exact h

private theorem line_cpow (m z v : ℂ) (t : ℝ) (hs : zline z v t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => (zline z v s)^m) (m*(zline z v t)^(m-1)*v) t :=
  (Complex.hasStrictDerivAt_cpow_const (c:=m) hs).hasDerivAt.comp t (zline_deriv z v t)

private theorem angular_deriv (m z v : ℂ) (t : ℝ) (hs : zline z v t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => A m (zline z v s)) (A1 m (zline z v t) v) t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (line_cpow m z v t hs)

/-- Angular jet on an arbitrary line through a point away from the cut. -/
theorem angular_jet (m z v : ℂ) (hz : z ∈ Complex.slitPlane) :
    LineJet (fun s => A m (zline z v s)) 0 (A1 m z v) (A2 m z v) := by
  have h0 : zline z v 0 = z := by simp [zline]
  have hz0 : zline z v 0 ∈ Complex.slitPlane := by rwa [h0]
  have hslit : ∀ᶠ s in 𝓝 (0:ℝ), zline z v s ∈ Complex.slitPlane :=
    (zline_deriv z v 0).continuousAt (Complex.isOpen_slitPlane.mem_nhds hz0)
  have de : deriv (fun s => A m (zline z v s)) =ᶠ[𝓝 0] fun s => A1 m (zline z v s) v := by
    filter_upwards [hslit] with s hs using (angular_deriv m z v s hs).deriv
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hslit] with s hs using (angular_deriv m z v s hs).differentiableAt
  · simpa only [h0] using angular_deriv m z v 0 hz0
  · have der := ((line_cpow (m-1) z v 0 hz0).const_mul m).mul_const v
    have im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) der
    apply HasDerivAt.congr_of_eventuallyEq _ de
    convert im using 1 <;> simp only [A1,A2,h0,Complex.imCLM_apply] <;>
      first | rfl | congr 1; ring

/-- Squared radius divided by two along a unit Cartesian axis. -/
def radialLine (s u t : ℝ) : ℝ := s+u*t+t^2/2

private theorem radial_deriv (s u t : ℝ) : HasDerivAt (radialLine s u) (u+t) t := by
  have idt := hasDerivAt_id' t
  have a := ((idt.const_mul u).const_add s).add ((idt.pow 2).div_const 2)
  refine a.congr_deriv ?_
  push_cast
  ring

/-- Polynomial radial jet. The second derivative has both a squared
linear drift and the unit second derivative of the squared radius. -/
theorem radial_jet (p : ℝ[X]) (s u : ℝ) :
    LineJet (fun t => p.eval (radialLine s u t)) 0 (p.derivative.eval s*u)
      (p.derivative.derivative.eval s*u^2+p.derivative.eval s) := by
  have H (q : ℝ[X]) (t : ℝ) : HasDerivAt (fun a => q.eval (radialLine s u a))
      (q.derivative.eval (radialLine s u t)*(u+t)) t :=
    (q.hasDerivAt (radialLine s u t)).comp t (radial_deriv s u t)
  have e : deriv (fun t => p.eval (radialLine s u t)) =
      fun t => p.derivative.eval (radialLine s u t)*(u+t) := funext fun t => (H p t).deriv
  refine ⟨.of_forall fun t => (H p t).differentiableAt,?_,?_⟩
  · simpa [radialLine] using H p 0
  · rw [e]
    have h := (H p.derivative 0).mul ((hasDerivAt_id' (0:ℝ)).const_add u)
    refine h.congr_deriv ?_
    have e0 : radialLine s u 0 = s := by simp [radialLine]
    rw [e0]
    ring

/-- The first and second derivatives of the angular–radial product
on the coordinate line; all terms used in the Laplacian are explicit. -/
theorem product_jet (m z v : ℂ) (hz : z ∈ Complex.slitPlane) (p : ℝ[X]) (s u : ℝ) :
    LineJet (fun t => A m (zline z v t)*p.eval (radialLine s u t)) 0
      (A1 m z v*p.eval s + A m z*(p.derivative.eval s*u))
      (A2 m z v*p.eval s + 2*A1 m z v*(p.derivative.eval s*u) +
        A m z*(p.derivative.derivative.eval s*u^2 + p.derivative.eval s)) := by
  simpa only [zline,radialLine,Complex.ofReal_zero,zero_mul,zero_pow (by decide : 2≠0),
    zero_div,mul_zero,add_zero] using (angular_jet m z v hz).mul (radial_jet p s u)

/-- The two Cartesian second angular derivatives cancel. -/
theorem harmonic (m z : ℂ) : A2 m z 1+A2 m z Complex.I = 0 := by
  simp [A2,Complex.I_sq]

/-- Euler homogeneity in Cartesian derivatives is exact on the chosen sheet. -/
theorem euler (m : ℝ) (z : ℂ) (hz : z ≠ 0) :
    z.re*A1 (m:ℂ) z 1+z.im*A1 (m:ℂ) z Complex.I = m*A (m:ℂ) z := by
  let c := (m:ℂ)*z^((m:ℂ)-1)
  have e : c*z = (m:ℂ)*z^(m:ℂ) := by
    dsimp only [c]
    rw [Complex.cpow_sub _ _ hz,Complex.cpow_one]
    field_simp [hz]
  have i := congrArg Complex.im e
  change z.re*(c*1).im+z.im*(c*Complex.I).im = _
  simpa [A,Complex.mul_im,mul_comm,add_comm] using i

end HearingTetrahedra.CrossMoment.OUAngularLine
