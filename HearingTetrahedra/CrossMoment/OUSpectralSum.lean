import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # The Abel finite part of the scalar OU spectrum
The first mode index is `l + 1`; the radial index `j` starts at zero.
All limits are for fixed positive `ν`, not uniformly in the wedge angle. -/
noncomputable section
open Filter
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUSpectralSum

def modeTrace (ν τ : ℝ) : ℝ :=
  ∑' l : ℕ, ∑' j : ℕ, Real.exp (-τ * (((l : ℝ) + 1) * ν + 2 * (j : ℝ)))

def abelTrace (ν τ : ℝ) : ℝ := 1 / (2 * Real.sinh τ * (Real.exp (ν * τ) - 1))

theorem modeTrace_div_exp {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    modeTrace ν τ / Real.exp τ = abelTrace ν τ := by
  let r := Real.exp (-(ν * τ))
  let s := Real.exp (-(2 * τ))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hν hτ))
  have hs : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ht (l j : ℕ) : Real.exp (-τ * (((l : ℝ) + 1) * ν + 2 * (j : ℝ))) =
      (r * r ^ l) * s ^ j := by
    dsimp only [r, s]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have htrace : modeTrace ν τ = r * (1 - s)⁻¹ * (1 - r)⁻¹ := by
    unfold modeTrace
    simp_rw [ht, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hs]
    calc
      (∑' l : ℕ, r * r ^ l * (1 - s)⁻¹) =
          ∑' l : ℕ, (r * (1 - s)⁻¹) * r ^ l := tsum_congr fun _ ↦ by ring
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  have hangular : r * (Real.exp (ν * τ) - 1) = 1 - r := by
    dsimp only [r]
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hradial : 2 * Real.sinh τ = Real.exp τ * (1 - s) := by
    rw [Real.sinh_eq, mul_sub, mul_one]
    dsimp only [s]
    rw [← Real.exp_add, show τ + -(2 * τ) = -τ by ring]
    ring
  have hp := Real.exp_pos τ
  have hq : 0 < Real.exp (ν * τ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hτ))
  rw [htrace]
  unfold abelTrace
  rw [hradial]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hp.ne' (sub_pos.mpr hs).ne') hq.ne')).2
  calc
    _ = (r * (Real.exp (ν * τ) - 1)) * (1 - r)⁻¹ := by
      field_simp [hp.ne', (sub_pos.mpr hr).ne', (sub_pos.mpr hs).ne']
    _ = 1 := by rw [hangular, mul_inv_cancel₀ (sub_pos.mpr hr).ne']

def finitePart (ν τ : ℝ) : ℝ := abelTrace ν τ -
  1 / (4 * ν * (Real.cosh τ - 1)) + 1 / (4 * Real.sqrt (2 * (Real.cosh τ - 1)))

private def rem3 (x : ℝ) : ℝ :=
  (Real.exp x - (1 + x + x^2 / 2 + x^3 / 6)) / x^3

@[simp] private lemma rem3_zero : rem3 0 = 0 := by norm_num [rem3]

private lemma rem3_cont : ContinuousAt rem3 0 := by
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero
  have hp (x : ℝ) :
      (∑ i ∈ Finset.range (3 + 1), x ^ i / (i.factorial : ℝ)) =
        1 + x + x^2 / 2 + x^3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  change Tendsto rem3 (𝓝 0) (𝓝 (rem3 0))
  rw [rem3_zero]
  simp only [hp] at h
  exact h

private def jet (a x : ℝ) : ℝ := a^3 * (1/6 + rem3 (a*x))

@[simp] private lemma jet_zero (a : ℝ) : jet a 0 = a^3 / 6 := by
  simp [jet]; ring

private lemma jet_cont (a : ℝ) : ContinuousAt (jet a) 0 := by
  have h : ContinuousAt (fun x : ℝ ↦ rem3 (a*x)) 0 :=
    (show ContinuousAt rem3 (a*0) by simpa only [mul_zero] using rem3_cont).comp
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ a*x) 0)
  unfold jet
  fun_prop

private lemma jet_exact (a x : ℝ) :
    Real.exp (a*x) = 1 + a*x + (a*x)^2/2 + x^3 * jet a x := by
  by_cases h : a*x = 0
  · rcases mul_eq_zero.mp h with rfl | rfl <;> simp [jet]
  · have hmul : rem3 (a*x) * (a*x)^3 =
        Real.exp (a*x) - (1 + a*x + (a*x)^2/2 + (a*x)^3/6) :=
      div_mul_cancel₀ _ (pow_ne_zero 3 h)
    unfold jet
    linear_combination -hmul

private lemma cancel {ν x S D W : ℝ} (hν : ν ≠ 0) (hx : x ≠ 0)
    (hS : S ≠ 0) (hD : D ≠ 0) (hW : W ≠ 0) (a b c : ℝ)
    (h1 : S = 2+x^2*a) (h2 : D = 2+x^2*b) (h3 : W = 2*ν+2*ν^2*x+x^2*c) :
    1 / ((x*S)*D*(x*W)) - 1 / (2*ν*(x*S)^2) + 1/(4*(x*S)) =
    (4*ν*a-4*c-2*b*W + ν*x*(a*D*W+2*b*W+4*c)+8*ν^3)/(4*ν*S^2*D*W) := by
  field_simp [hν,hx,hS,hD,hW]
  rw [h1,h2,h3]
  ring

private theorem finitePart_double {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ finitePart ν (2*x)) (𝓝[>] 0) (𝓝 ((ν-ν⁻¹)/24)) := by
  let a := fun x : ℝ ↦ jet 1 x - jet (-1) x
  let b := fun x : ℝ ↦ 1 + x*(jet 1 x + jet (-1) x)
  let c := jet (2*ν)
  let S := fun x : ℝ ↦ 2 + x^2*a x
  let D := fun x : ℝ ↦ 2 + x^2*b x
  let W := fun x : ℝ ↦ 2*ν + 2*ν^2*x + x^2*c x
  let F := fun x : ℝ ↦
    (4*ν*a x-4*c x-2*b x*W x+ν*x*(a x*D x*W x+2*b x*W x+4*c x)+8*ν^3) /
      (4*ν*(S x)^2*D x*W x)
  have hF : ContinuousAt F 0 := by
    have h1 := jet_cont 1
    have h2 := jet_cont (-1)
    have h3 := jet_cont (2*ν)
    have hd0 : 4*ν*(S 0)^2*D 0*W 0 ≠ 0 := by
      dsimp only [S,D,W]
      simpa using (by positivity : 4*ν*(2 : ℝ)^2*2*(2*ν) ≠ 0)
    dsimp only [F]
    refine ContinuousAt.div (g := fun x : ℝ ↦ 4*ν*(S x)^2*D x*W x) ?_ ?_ hd0
    all_goals dsimp only [a,b,c,S,D,W]; fun_prop
  have hF0 : F 0 = (ν-ν⁻¹)/24 := by
    dsimp only [F,S,D,W,a,b,c]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, jet_zero]
    field_simp [hν.ne']; ring
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 ((ν-ν⁻¹)/24)) := by
    rw [← hF0]
    exact hF.continuousWithinAt
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have hplus := jet_exact 1 x
  have hminus := jet_exact (-1) x
  simp only [one_mul, neg_one_mul] at hplus hminus
  have hs : Real.exp x - Real.exp (-x) = x*S x := by
    dsimp only [S,a]
    linear_combination hplus - hminus
  have hd : Real.exp x + Real.exp (-x) = D x := by
    dsimp only [D,b]
    linear_combination hplus + hminus
  have hw : Real.exp (ν*(2*x)) - 1 = x*W x := by
    rw [show ν*(2*x)=(2*ν)*x by ring]
    dsimp only [W,c]
    linear_combination jet_exact (2*ν) x
  have hspos : 0 < x*S x := hs ▸ sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hdpos : 0 < D x := hd ▸ add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have hwpos : 0 < x*W x := hw ▸ sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hS : S x ≠ 0 := fun h ↦ by simp [h] at hspos
  have hW : W x ≠ 0 := fun h ↦ by simp [h] at hwpos
  have hsh : 2 * Real.sinh x = x*S x := by rw [Real.sinh_eq]; linarith only [hs]
  have hch : 2 * Real.cosh x = D x := by rw [Real.cosh_eq]; linarith only [hd]
  have h2s : 2 * Real.sinh (2*x) = (x*S x)*D x := by
    rw [Real.sinh_two_mul, ← hsh, ← hch]
    ring
  have h2e : Real.cosh (2*x)-1 = (x*S x)^2/2 := by
    rw [Real.cosh_two_mul, ← hsh]
    nlinarith only [Real.cosh_sq_sub_sinh_sq x]
  have hroot : Real.sqrt (2 * (Real.cosh (2*x)-1)) = x*S x := by
    rw [h2e, show 2*((x*S x)^2/2)=(x*S x)^2 by ring, Real.sqrt_sq hspos.le]
  symm
  unfold finitePart abelTrace
  rw [hroot,h2e,h2s,hw,show 4*ν*((x*S x)^2/2)=2*ν*(x*S x)^2 by ring]
  exact cancel hν.ne' hx.ne' hS hdpos.ne' hW (a x) (b x) (c x) rfl rfl rfl

theorem finitePart_tendsto {ν : ℝ} (hν : 0 < ν) :
    Tendsto (finitePart ν) (𝓝[>] 0) (𝓝 ((ν-ν⁻¹)/24)) := by
  have hh : Tendsto (fun τ : ℝ ↦ τ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : ContinuousAt (fun τ : ℝ ↦ τ/2) 0 := by fun_prop
      have h : Tendsto (fun τ : ℝ ↦ τ/2) (𝓝[>] 0) (𝓝 (0/2)) := hc.continuousWithinAt
      simpa only [zero_div] using h
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact div_pos (show (0:ℝ) < τ from hτ) (by norm_num : (0:ℝ) < 2)
  apply ((finitePart_double hν).comp hh).congr
  intro τ
  change finitePart ν (2*(τ/2)) = finitePart ν τ
  rw [show 2*(τ/2)=τ by ring]

theorem gamma_of_corner {γ θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi)
    (h : (γ + Real.cos θ) / (4 * Real.pi * Real.sin θ) =
      (Real.pi / θ - (Real.pi / θ)⁻¹) / 24) :
    γ = (Real.pi^2 - θ^2)*Real.sin θ/(6*θ) - Real.cos θ := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ hπ).ne'
  have hden : 4 * Real.pi * Real.sin θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hs
  have he := (div_eq_iff hden).mp h
  calc
    γ = (Real.pi / θ - (Real.pi / θ)⁻¹) / 24 *
        (4 * Real.pi * Real.sin θ) - Real.cos θ := by linarith only [he]
    _ = _ := by field_simp [Real.pi_pos.ne', hθ.ne']; ring

end HearingTetrahedra.CrossMoment.OUSpectralSum
