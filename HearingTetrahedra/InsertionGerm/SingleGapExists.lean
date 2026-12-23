import HearingTetrahedra.InsertionGerm.SingleOrder

/-!
# Orders with a single vanishing weight

In a space whose dimension is the number of free labels, every enclosing ball with exactly one
vanishing weight provides the enumeration and the unit normal used in the reduction to one
dimension.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- A vector on which all independent directions of full number vanish is zero. -/
theorem eq_zero_of_inner_eq_zero (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    (k : Fin (n + 1)) {u : V} (hu : ∀ l ≠ k, ⟪cutDirection a σ k l, u⟫ = 0) : u = 0 := by
  have h1 := linearIndependent_cutDirection (σ := σ) ha hb k
  have hcard : Fintype.card {l // l ≠ k} = finrank ℝ V := by
    rw [hV, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Nat.add_sub_cancel]
  have h2 := h1.span_eq_top_of_card_eq_finrank' hcard
  have h3 : u ∈ (Submodule.span ℝ (Set.range fun l : {l // l ≠ k} => cutDirection a σ k l))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact hu l l.2
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  rwa [h2, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h3

/-- **Existence of the normal frame.** -/
theorem nonempty_normalFrame (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    {k l₀ : Fin (n + 1)} (hkl : k ≠ l₀) : Nonempty (NormalFrame a σ k l₀ (n - 1)) := by
  classical
  have hn : 1 ≤ n := by
    by_contra h
    have h1 : n = 0 := by omega
    subst h1
    exact hkl (Fin.ext (by omega))
  have hcard : #(fullGaps k l₀) = n - 1 := by
    have h1 : fullGaps k l₀ = (univ.erase k).erase l₀ := by
      ext l
      simp [fullGaps, and_comm]
    rw [h1,
      card_erase_of_mem (mem_erase.mpr ⟨hkl.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  let e : Fin (n - 1) ≃ fullGaps k l₀ := ((fullGaps k l₀).equivFinOfCardEq hcard).symm
  let U := Submodule.span ℝ (Set.range fun i => cutDirection a σ k (e i))
  have hU : finrank ℝ U ≤ n - 1 := by
    refine (finrank_range_le_card _).trans (le_of_eq ?_)
    rw [Fintype.card_fin]
  have h2 := U.finrank_add_finrank_orthogonal
  have h3 : 0 < finrank ℝ Uᗮ := by omega
  have : Nontrivial Uᗮ := finrank_pos_iff.mp h3
  obtain ⟨⟨u, huU⟩, hu⟩ := exists_ne (0 : Uᗮ)
  have hu0 : u ≠ 0 := fun h => hu (Subtype.ext h)
  have horth (i : Fin (n - 1)) : ⟪cutDirection a σ k (e i), u⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp huU _ (Submodule.subset_span ⟨i, rfl⟩)
  have hne : ⟪cutDirection a σ k l₀, u⟫ ≠ 0 := by
    intro h
    refine hu0 (eq_zero_of_inner_eq_zero (σ := σ) ha hb hV k fun l hl => ?_)
    by_cases hl' : l = l₀
    · rw [hl', h]
    · have hmem : l ∈ fullGaps k l₀ := by simp [fullGaps, hl, hl']
      have h4 := horth (e.symm ⟨l, hmem⟩)
      rwa [Equiv.apply_symm_apply] at h4
  -- the sign and the normalization
  set y := ⟪cutDirection a σ k l₀, u⟫ with hy
  let c : ℝ := y / (|y| * ‖u‖)
  have hu1 : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hy1 : 0 < |y| := abs_pos.mpr hne
  refine ⟨⟨e, by omega, c • u, ?_, fun i => ?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_of_pos hu1]
    field_simp
  · rw [real_inner_smul_right, horth, mul_zero]
  · rw [real_inner_smul_right, ← hy, div_mul_eq_mul_div]
    exact div_pos (mul_self_pos.mpr hne) (by positivity)

/-- **Every order with exactly one vanishing weight has a single gap.** -/
theorem nonempty_singleGap (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {l₀ : Fin (n + 1)}
    (hw₀ : B.weight l₀ = 0) (hw : ∀ l ≠ l₀, 0 < B.weight l) : Nonempty (SingleGap B) := by
  obtain ⟨k, hk⟩ : ∃ k, k ≠ l₀ := by
    by_contra h
    push Not at h
    have h1 := B.weight_sum
    rw [sum_eq_zero fun l _ => by rw [h l, hw₀]] at h1
    exact zero_ne_one h1
  obtain ⟨F⟩ := nonempty_normalFrame (σ := σ) ha hb hV hk
  exact ⟨⟨k, l₀, n - 1, F, hk, hw₀, fun l hl => B.slack_eq_zero (hw l hl)⟩⟩

end HearingTetrahedra.InsertionGerm
