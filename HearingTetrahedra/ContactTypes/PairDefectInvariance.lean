import HearingTetrahedra.ContactTypes.PairDefect

/-!
# Intrinsic zero/nonzero of the saturated partition numerator

The argument uses the three unordered products of complementary face dots.
In the saturated chart the first product vanishes, and the other two differ
by the division-free transverse product. The resulting squared numerator
is independent even of arbitrary face relabeling. No witness uniqueness,
spectral label, or nonproduct hypothesis is needed.

Invariant zero/nonzero partition tests.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped RealInnerProductSpace

/-- Symmetric polynomial in the three complementary-pair dot products. -/
def pairDiscriminant (u : Face → Point) : ℝ :=
  let p := ⟪u 0,u 1⟫ * ⟪u 2,u 3⟫
  let q := ⟪u 0,u 2⟫ * ⟪u 1,u 3⟫
  let r := ⟪u 0,u 3⟫ * ⟪u 1,u 2⟫
  2*(p^2+q^2+r^2)-(p+q+r)^2

/-- A neighboring transposition permutes complementary-pair products; the symmetric polynomial is invariant. -/
theorem pairDiscriminant_swap (u : Face → Point) (i : Fin 3) :
    pairDiscriminant (u ∘ Equiv.swap i.castSucc i.succ) =
      pairDiscriminant u := by
  fin_cases i
  · change pairDiscriminant (u ∘ Equiv.swap 0 1) = _
    simp +decide [pairDiscriminant, Function.comp_apply, Equiv.swap_apply_def,
      real_inner_comm] ; ring
  · change pairDiscriminant (u ∘ Equiv.swap 1 2) = _
    simp +decide [pairDiscriminant, Function.comp_apply, Equiv.swap_apply_def,
      real_inner_comm] ; ring
  · change pairDiscriminant (u ∘ Equiv.swap 2 3) = _
    simp +decide [pairDiscriminant, Function.comp_apply, Equiv.swap_apply_def,
      real_inner_comm] ; ring

/-- Global relabeling invariance by the same adjacent-transposition induction
as OrderTransport.orderRel_perm. -/
theorem pairDiscriminant_perm (u : Face → Point) (σ : Equiv.Perm Face) :
    pairDiscriminant (u ∘ σ) = pairDiscriminant u := by
  refine Submonoid.induction_of_closure_eq_top_right (M := Equiv.Perm Face)
    (motive := fun ρ => pairDiscriminant (u ∘ ρ) = pairDiscriminant u)
    (Equiv.Perm.mclosure_swap_castSucc_succ 3) σ ?_ ?_
  · rfl
  · intro ρ _ hψ hρ
    obtain ⟨i,rfl⟩ := hψ
    exact (pairDiscriminant_swap (u ∘ ρ) i).trans hρ

/-- Saturation gives both face-dot zeros and the precise difference of the
other two complementary products. All formulas use the physical area units. -/
theorem saturated_pair_formula (a b c d : Point)
    (hbal : a+b+c+d=0)
    (hx : ‖a-(1/2:ℝ) • (a+b)‖=‖a+b‖/2)
    (hy : ‖-c-(1/2:ℝ) • (a+b)‖=‖a+b‖/2) :
    ⟪a,b⟫=0 ∧ ⟪c,d⟫=0 ∧
    numerator (![0,a,a+b,-c] : Face → Point) =
      -2*(⟪a,c⟫*⟪b,d⟫-⟪a,d⟫*⟪b,c⟫) := by
  have hD : d= -(a+b+c) := eq_neg_of_add_eq_zero_right hbal
  have hab : ⟪a,b⟫=0 := by
    have e := midpoint_dot hx
    rw [inner_add_right,real_inner_self_eq_norm_sq] at e
    linarith
  have hbc : ⟪b,c⟫= -‖c‖^2-⟪a,c⟫ := by
    have e := midpoint_dot hy
    rw [inner_neg_left,inner_add_right,norm_neg] at e
    simp only [real_inner_comm] at e ⊢
    linarith
  have hcd : ⟪c,d⟫=0 := by
    rw [hD,inner_neg_right,inner_add_right,inner_add_right]
    simp only [real_inner_comm,real_inner_self_eq_norm_sq,hbc]
    ring
  have had : ⟪a,d⟫= -‖a‖^2-⟪a,c⟫ := by
    rw [hD,inner_neg_right,inner_add_right,inner_add_right]
    simp only [real_inner_self_eq_norm_sq,hab]
    ring
  have hbd : ⟪b,d⟫= -‖b‖^2-⟪b,c⟫ := by
    rw [hD,inner_neg_right,inner_add_right,inner_add_right]
    simp only [real_inner_comm,real_inner_self_eq_norm_sq,hab]
    ring
  refine ⟨hab,hcd,?_⟩
  have h := numerator_saturated hx hy
  rw [transversePair,midpoint_dot hx,midpoint_dot hy,inner_neg_right,norm_neg,
    norm_add_sq_real,hab] at h
  rw [had,hbd,hbc]
  linear_combination h

/-- The squared numerator is four times the intrinsic symmetric polynomial. -/
theorem saturated_pair_square (u : Face → Point)
    (hbal : u 0+u 1+u 2+u 3=0)
    (hx : ‖u 0-(1/2:ℝ) • (u 0+u 1)‖=‖u 0+u 1‖/2)
    (hy : ‖-u 2-(1/2:ℝ) • (u 0+u 1)‖=‖u 0+u 1‖/2) :
    numerator (![0,u 0,u 0+u 1,-u 2] : Face → Point)^2 =
      4*pairDiscriminant u := by
  obtain ⟨h₀,h₁,h₂⟩ := saturated_pair_formula (u 0) (u 1) (u 2) (u 3)
    hbal hx hy
  rw [h₂]
  simp only [pairDiscriminant,h₀,h₁,zero_mul,zero_pow (by decide : 2≠0),zero_add]
  ring

/-- Each Partition witness gives precisely the same Boolean test. -/
theorem Pair.discriminant {v : Face → Point} {zero : Bool}
    (h : Pair v zero) :
    pairDiscriminant (steps v)=0 ↔ zero=true := by
  obtain ⟨σ,hx,hy,hz⟩ := h
  have hsq := saturated_pair_square (steps v ∘ σ) (relabel_balance v σ) hx hy
  rw [pairDiscriminant_perm (steps v) σ] at hsq
  have eq0 :
      numerator (![0,steps v (σ 0),steps v (σ 0)+steps v (σ 1),-steps v (σ 2)]
        : Face → Point)=0 ↔ pairDiscriminant (steps v)=0 := by
    constructor
    · intro H
      change numerator (![0,steps v (σ 0),steps v (σ 0)+steps v (σ 1),-steps v (σ 2)]
        : Face → Point)^2 = 4*pairDiscriminant (steps v) at hsq
      rw [H] at hsq
      linarith
    · intro H
      rw [H,mul_zero] at hsq
      have e : numerator (![0,steps v (σ 0),steps v (σ 0)+steps v (σ 1),-steps v (σ 2)]
        : Face → Point) * numerator (![0,steps v (σ 0),steps v (σ 0)+steps v (σ 1),
        -steps v (σ 2)] : Face → Point)=0 := by
        simpa only [pow_two,Function.comp_apply] using hsq
      rcases mul_eq_zero.mp e with e | e <;> exact e
  exact eq0.symm.trans hz

end HearingTetrahedra.ContactTypes
