import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Smooth families with a common compact support

If every spatial derivative of a family is jointly continuous and every slice is supported in
one compact set, the family is continuous in the Schwartz topology. This is the
parameter-continuity statement used for Morse-chart transport.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff SchwartzMap

namespace HearingTetrahedra.StationaryPhase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity of all spatial derivatives and a common compact support
imply continuity in the Schwartz topology. -/
theorem continuous_toSchwartzMap_of_compact {P : Type*} [TopologicalSpace P]
    {K : Set E} (hK : IsCompact K) (F : P → E → ℂ)
    (hF : ∀ p, ContDiff ℝ ∞ (F p)) (hs : ∀ p, tsupport (F p) ⊆ K)
    (hd : ∀ n : ℕ, Continuous (fun z : P × E => iteratedFDeriv ℝ n (F z.1) z.2)) :
    let hc : ∀ p, HasCompactSupport (F p) := fun p =>
      hK.of_isClosed_subset (isClosed_tsupport _) (hs p)
    Continuous (fun p => (hc p).toSchwartzMap (hF p)) := by
  let hc : ∀ p, HasCompactSupport (F p) := fun p =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hs p)
  let a : P → SchwartzMap E ℂ := fun p => (hc p).toSchwartzMap (hF p)
  change Continuous a
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds a (a p)).mpr
  rintro ⟨k, n⟩ ε hε
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_norm.pow k).continuousOn
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hw (x : E) (hx : x ∈ K) : ‖x‖ ^ k ≤ M := by
    have h : ‖x‖ ^ k ≤ B := by simpa using hB x hx
    exact h.trans (le_max_left _ _)
  have hD : 0 < M + 1 := by linarith
  let δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε hD
  let D : P × E → E[×n]→L[ℝ]ℂ := fun z => iteratedFDeriv ℝ n (F z.1) z.2
  let G : P × E → E[×n]→L[ℝ]ℂ := fun z => D z - D (p, z.2)
  have hG : Continuous G := (hd n).sub
    ((hd n).comp (continuous_const.prodMk continuous_snd))
  have hev (x : E) (_ : x ∈ K) :
      ∀ᶠ z : P × E in 𝓝 (p, x), ‖D z - D (p, z.2)‖ < δ := by
    have ht := Metric.tendsto_nhds.mp (hG.continuousAt (x := (p, x))) δ hδ
    simpa only [G, dist_eq_norm, sub_self, sub_zero] using ht
  have hu : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ‖D (q, x) - D (p, x)‖ < δ :=
    hK.eventually_forall_of_forall_eventually hev
  filter_upwards [hu] with q hq
  simp only [SchwartzMap.schwartzSeminormFamily_apply]
  have hMD : M * δ < ε := by
    calc
      M * δ = (M / (M + 1)) * ε := by simp only [δ]; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hD).mpr (by linarith)) hε
      _ = ε := one_mul _
  apply (SchwartzMap.seminorm_le_bound ℝ k n (a q - a p)
    (mul_nonneg hM hδ.le) ?_).trans_lt hMD
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (F q - F p) x‖ ≤ M * δ
  rw [iteratedFDeriv_sub_apply (contDiff_infty.mp (hF q) n).contDiffAt
    (contDiff_infty.mp (hF p) n).contDiffAt]
  change ‖x‖ ^ k * ‖D (q, x) - D (p, x)‖ ≤ M * δ
  by_cases hx : x ∈ K
  · exact (mul_le_mul_of_nonneg_left (hq x hx).le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hw x hx) hδ.le)
  · have hsub : tsupport (F q - F p) ⊆ K :=
      (tsupport_sub (F q) (F p)).trans (union_subset (hs q) (hs p))
    have hz : D (q, x) - D (p, x) = 0 := by
      change iteratedFDeriv ℝ n (F q) x - iteratedFDeriv ℝ n (F p) x = 0
      rw [← iteratedFDeriv_sub_apply (contDiff_infty.mp (hF q) n).contDiffAt
        (contDiff_infty.mp (hF p) n).contDiffAt]
      apply image_eq_zero_of_notMem_tsupport
      intro hxt
      exact hx (hsub (tsupport_iteratedFDeriv_subset n hxt))
    simp [hz, mul_nonneg hM hδ.le]

end HearingTetrahedra.StationaryPhase
