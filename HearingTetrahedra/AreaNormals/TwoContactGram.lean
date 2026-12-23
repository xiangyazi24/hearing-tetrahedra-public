import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Gram relations for the type `single false`

The algebraic relations between the inner products of the four area vectors when one area vector is
a diameter of the least enclosing sphere and exactly two neighbours touch it.
-/

namespace HearingTetrahedra.AreaNormals.TwoContactGram

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closure and balance determine the Gram entries of four area vectors in terms of
`⟪b, d⟫_ℝ` and the norms of `b`, `c`, and `d`. -/
theorem key_relations {a b c d : E}
    (hclosure : a + b + c + d = 0)
    (hb : ⟪b, c⟫_ℝ + ⟪b, d⟫_ℝ = 0)
    (hc : ⟪c, b⟫_ℝ + ⟪c, d⟫_ℝ = 0) :
    let k := ⟪b, d⟫_ℝ
    ⟪c, d⟫_ℝ = k ∧
      ⟪b, c⟫_ℝ = -k ∧
      ⟪a, d⟫_ℝ = -‖d‖ ^ 2 - 2 * k ∧
      ⟪a, b⟫_ℝ = -‖b‖ ^ 2 ∧
      ⟪a, c⟫_ℝ = -‖c‖ ^ 2 ∧
      ‖a‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + 2 * k := by
  dsimp only
  have ha : a = -(b + c + d) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      a + (b + c + d) = a + b + c + d := by abel
      _ = 0 := hclosure
  have hbc : ⟪b, c⟫_ℝ = -⟪b, d⟫_ℝ := by linarith
  have hcd : ⟪c, d⟫_ℝ = ⟪b, d⟫_ℝ := by
    rw [real_inner_comm b c] at hc
    linarith
  have had : ⟪a, d⟫_ℝ = -‖d‖ ^ 2 - 2 * ⟪b, d⟫_ℝ := by
    rw [ha, inner_neg_left, inner_add_left, inner_add_left, hcd,
      real_inner_self_eq_norm_sq]
    ring
  have hab : ⟪a, b⟫_ℝ = -‖b‖ ^ 2 := by
    rw [ha, inner_neg_left, inner_add_left, inner_add_left,
      real_inner_comm b c, real_inner_comm b d, hbc, real_inner_self_eq_norm_sq]
    ring
  have hac : ⟪a, c⟫_ℝ = -‖c‖ ^ 2 := by
    rw [ha, inner_neg_left, inner_add_left, inner_add_left, hbc,
      real_inner_comm c d, hcd, real_inner_self_eq_norm_sq]
    ring
  refine ⟨hcd, hbc, had, hab, hac, ?_⟩
  calc
    ‖a‖ ^ 2 = ⟪a, a⟫_ℝ := (real_inner_self_eq_norm_sq a).symm
    _ = -(⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ + ⟪a, d⟫_ℝ) := by
      rw [ha, inner_neg_right, inner_add_right, inner_add_right]
    _ = ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪b, d⟫_ℝ := by
      rw [hab, hac, had]
      ring

/-- The three norms and `⟪b, d⟫_ℝ` determine all ten unordered Gram entries,
including the four diagonal entries, for two closed balanced quadruples. -/
theorem gram_determination {a b c d a' b' c' d' : E}
    (hclosure : a + b + c + d = 0)
    (hb : ⟪b, c⟫_ℝ + ⟪b, d⟫_ℝ = 0)
    (hc : ⟪c, b⟫_ℝ + ⟪c, d⟫_ℝ = 0)
    (hclosure' : a' + b' + c' + d' = 0)
    (hb' : ⟪b', c'⟫_ℝ + ⟪b', d'⟫_ℝ = 0)
    (hc' : ⟪c', b'⟫_ℝ + ⟪c', d'⟫_ℝ = 0)
    (hnb : ‖b‖ = ‖b'‖) (hnc : ‖c‖ = ‖c'‖) (hnd : ‖d‖ = ‖d'‖)
    (hbd : ⟪b, d⟫_ℝ = ⟪b', d'⟫_ℝ) :
    ⟪a, a⟫_ℝ = ⟪a', a'⟫_ℝ ∧
      ⟪b, b⟫_ℝ = ⟪b', b'⟫_ℝ ∧
      ⟪c, c⟫_ℝ = ⟪c', c'⟫_ℝ ∧
      ⟪d, d⟫_ℝ = ⟪d', d'⟫_ℝ ∧
      ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ ∧
      ⟪a, c⟫_ℝ = ⟪a', c'⟫_ℝ ∧
      ⟪a, d⟫_ℝ = ⟪a', d'⟫_ℝ ∧
      ⟪b, c⟫_ℝ = ⟪b', c'⟫_ℝ ∧
      ⟪b, d⟫_ℝ = ⟪b', d'⟫_ℝ ∧
      ⟪c, d⟫_ℝ = ⟪c', d'⟫_ℝ := by
  obtain ⟨hcd, hbc, had, hab, hac, ha⟩ := key_relations hclosure hb hc
  obtain ⟨hcd', hbc', had', hab', hac', ha'⟩ := key_relations hclosure' hb' hc'
  have hnb_sq : ‖b‖ ^ 2 = ‖b'‖ ^ 2 := by rw [hnb]
  have hnc_sq : ‖c‖ ^ 2 = ‖c'‖ ^ 2 := by rw [hnc]
  have hnd_sq : ‖d‖ ^ 2 = ‖d'‖ ^ 2 := by rw [hnd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbd, ?_⟩
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, ha',
      hnb_sq, hnc_sq, hnd_sq, hbd]
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnb_sq]
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnc_sq]
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnd_sq]
  · rw [hab, hab', hnb_sq]
  · rw [hac, hac', hnc_sq]
  · rw [had, had', hnd_sq, hbd]
  · rw [hbc, hbc', hbd]
  · rw [hcd, hcd', hbd]

/-- Negative slack `⟪a, d⟫_ℝ + ‖d‖ ^ 2` forces `⟪b, d⟫_ℝ` to be positive. -/
theorem positive_of_negative_slack {a b c d : E}
    (hclosure : a + b + c + d = 0)
    (hb : ⟪b, c⟫_ℝ + ⟪b, d⟫_ℝ = 0)
    (hc : ⟪c, b⟫_ℝ + ⟪c, d⟫_ℝ = 0)
    (hslack : ⟪a, d⟫_ℝ + ‖d‖ ^ 2 < 0) :
    0 < ⟪b, d⟫_ℝ := by
  have had := (key_relations hclosure hb hc).2.2.1
  linarith

end HearingTetrahedra.AreaNormals.TwoContactGram
