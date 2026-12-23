import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Separation from all four optical poles on the retained window -/

noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set

/-- Smallest of the four positive denominator gaps at zero hyperbolic distance. -/
def opticalGap (nu p q : ℝ) : ℝ :=
  min (min (1-cos (nu*(π+(p+q)))) (1-cos (nu*(π-(p+q)))))
      (min (1-cos (nu*(π+(p-q)))) (1-cos (nu*(π-(p-q)))))

private theorem phase_gap {th x : ℝ} (ht : 0 < th) (hx : 0 < x) (hx' : x < 2*th) :
    0 < 1-cos ((π/th)*x) := by
  have h0 : 0 < (π/th)*x := by positivity
  have h2 : (π/th)*x < 2*π := by
    calc
      _ < (π/th)*(2*th) := mul_lt_mul_of_pos_left hx' (div_pos pi_pos ht)
      _ = _ := by field_simp
  apply sub_pos.mpr
  apply lt_of_le_of_ne (cos_le_one _)
  intro eqn
  exact h0.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos] : -(2*π) < (π/th)*x) h2).mp eqn)

private theorem phase_gap_second {th x : ℝ} (ht : 0 < th) (hx : 2*th < x) (hx' : x < 4*th) :
    0 < 1-cos ((π/th)*x) := by
  have h := phase_gap ht (show 0 < x-2*th by linarith) (show x-2*th < 2*th by linarith)
  rw [show (π/th)*(x-2*th) = (π/th)*x-2*π by field_simp,
    cos_sub_two_pi] at h
  exact h

/-- The optical inequalities give strictly positive separation for each sign,
including the second period of the sum angle. -/
theorem opticalGap_pos {th p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : p+q < π) (hc : 2*th-p-q < π) (hd : |p-q| < 2*th-π) :
    0 < opticalGap (π/th) p q := by
  have hd' := abs_lt.mp hd
  have hth : 0 < th := by linarith [abs_nonneg (p-q),pi_pos]
  have h₁ : 0 < 1-cos ((π/th)*(π+(p+q))) :=
    phase_gap_second (x := π+(p+q)) hth (by linarith) (by linarith)
  have h₂ : 0 < 1-cos ((π/th)*(π-(p+q))) :=
    phase_gap (x := π-(p+q)) hth (by linarith) (by linarith)
  have h₃ : 0 < 1-cos ((π/th)*(π+(p-q))) :=
    phase_gap (x := π+(p-q)) hth (by linarith) (by linarith)
  have h₄ : 0 < 1-cos ((π/th)*(π-(p-q))) :=
    phase_gap (x := π-(p-q)) hth (by linarith) (by linarith)
  simp only [opticalGap, lt_min_iff]
  exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

/-- The four optical gaps vary continuously with the two angles. -/
theorem continuous_opticalGap (nu : ℝ) :
    Continuous (fun x : ℝ × ℝ => opticalGap nu x.1 x.2) := by
  unfold opticalGap
  fun_prop

/-- A positive continuous function on a nonempty compact rectangle has a
positive lower bound. -/
theorem uniform_compact_of_positive {f : ℝ × ℝ → ℝ} {p₀ p₁ q₀ q₁ : ℝ}
    (hp : p₀ ≤ p₁) (hq : q₀ ≤ q₁) (hf : Continuous f)
    (hpos : ∀ p ∈ Icc p₀ p₁, ∀ q ∈ Icc q₀ q₁, 0 < f (p,q)) :
    ∃ eta > (0:ℝ), ∀ p ∈ Icc p₀ p₁, ∀ q ∈ Icc q₀ q₁,
      eta ≤ f (p,q) := by
  let P := Icc p₀ p₁
  let Q := Icc q₀ q₁
  have hc : IsCompact (P ×ˢ Q) := isCompact_Icc.prod isCompact_Icc
  have hi : (P ×ˢ Q).Nonempty := ⟨(p₀,q₀), ⟨left_mem_Icc.mpr hp, left_mem_Icc.mpr hq⟩⟩
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn (f := f) hi hf.continuousOn
  exact ⟨f x, hpos x.1 hx.1 x.2 hx.2,
    fun p hp' q hq' => hmin (show (p,q) ∈ P ×ˢ Q from ⟨hp',hq'⟩)⟩

/-- A single denominator guard works on the entire product of closed windows. -/
theorem opticalGap_uniform (D : PlanarBlock) (U : OpticalWindows D) :
    ∃ eta > (0:ℝ), ∀ p ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi),
      ∀ q ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi), eta ≤ opticalGap D.nu p q := by
  apply uniform_compact_of_positive (f := fun x : ℝ × ℝ => opticalGap D.nu x.1 x.2)
    (by linarith [U.phi_pos]) (by linarith [U.psi_pos]) (continuous_opticalGap D.nu)
  intro p hp q hq
  obtain ⟨hp,_,hq,_,hs,hc',hd⟩ := U.strict p hp q hq
  simpa only [PlanarBlock.nu] using
    (opticalGap_pos (th := D.theta) hp hq hs hc' hd)

/-- A guard supplies both the endpoint cotangent denominators and their
difference-of-cosines denominator, without dividing through a pole. -/
theorem endpoint_guard {a b : ℝ} (hp : 0 < 1-cos (a+b)) (hm : 0 < 1-cos (a-b)) :
    cos b - cos a ≠ 0 := by
  have h : (1-cos (a+b))*(1-cos (a-b)) = (cos b-cos a)^2 := by
    rw [cos_add,cos_sub]
    have ha := sin_sq_add_cos_sq a
    have hb := sin_sq_add_cos_sq b
    calc
      _ = 1-2*cos a*cos b+(cos a)^2*(cos b)^2-(sin a)^2*(sin b)^2 := by ring
      _ = _ := by rw [show sin a^2 = 1-cos a^2 by linarith,
                       show sin b^2 = 1-cos b^2 by linarith]; ring
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at h
  exact (mul_pos hp hm).ne' h

end HearingTetrahedra.GermFormula.BlockAmplitude
