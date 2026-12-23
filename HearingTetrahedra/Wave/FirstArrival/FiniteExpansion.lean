import HearingTetrahedra.Wave.HalfSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Finite sums of trace expansions -/

noncomputable section

open Filter
open scoped BigOperators Topology
open HearingTetrahedra.ActiveRow

namespace HearingTetrahedra.Rigidity

/-- A selected symbol, with the positive glide coefficient removed. -/
def SelectedExpansion (f : ℝ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∃ (N : ℕ) (d : ℕ → ℂ), (0 < N → d (N - 1) = 0) ∧
    (∀ j, c j = d (N + 1 + 2 * j)) ∧ FullExpansionFrom N f d

private theorem fullExpansionFrom_sumTwo {N : ℕ} {f g : ℝ → ℂ} {d e : ℕ → ℂ}
    (hf : FullExpansionFrom N f d) (hg : FullExpansionFrom N g e) :
    FullExpansionFrom N (fun k => f k + g k) (fun j => d j + e j) := by
  have h := fullExpansionFrom_sub hf (fullExpansionFrom_const_smul (-1 : ℂ) hg)
  simpa only [neg_mul, one_mul, sub_neg_eq_add] using h

private theorem shifted_glideCoeff {N s : ℕ} {d : ℕ → ℂ}
    (hd : 0 < N → d (N - 1) = 0) (h : 0 < N + s) :
    shiftCoeffs s d (N + s - 1) = 0 := by
  unfold shiftCoeffs
  split_ifs with hs
  · rfl
  · rw [show N + s - 1 - s = N - 1 by omega]
    exact hd (by omega)

/-- Two selected expansions can be added after aligning their finite top powers. -/
theorem SelectedExpansion.add {f g : ℝ → ℂ} {c e : ℕ → ℂ}
    (hf : SelectedExpansion f c) (hg : SelectedExpansion g e) :
    SelectedExpansion (fun k => f k + g k) (fun j => c j + e j) := by
  obtain ⟨N, d, hd0, hdc, hd⟩ := hf
  obtain ⟨M, b, hb0, hbe, hb⟩ := hg
  have hb' := fullExpansionFrom_add hb N
  rw [Nat.add_comm M N] at hb'
  refine ⟨N + M, fun j => shiftCoeffs M d j + shiftCoeffs N b j, ?_, ?_, ?_⟩
  · intro h
    dsimp only
    rw [shifted_glideCoeff hd0 h, zero_add, Nat.add_comm N M,
      shifted_glideCoeff hb0 (by omega : 0 < M + N)]
  · intro j
    dsimp only
    rw [hdc j, hbe j]
    rw [show N + M + 1 + 2 * j = M + (N + 1 + 2 * j) by omega, shiftCoeffs_add]
    rw [show M + (N + 1 + 2 * j) = N + (M + 1 + 2 * j) by omega, shiftCoeffs_add]
  · exact fullExpansionFrom_sumTwo (fullExpansionFrom_add hd M) hb'

private theorem analyticAt_sumFinset {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, g i z) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem iteratedDeriv_sumFinset {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) (j : ℕ) :
    iteratedDeriv j (fun z => ∑ i ∈ s, g i z) 0 =
      ∑ i ∈ s, iteratedDeriv j (g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ l ∈ s, AnalyticAt ℂ (g l) 0 := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [iteratedDeriv_fun_add (h i (Finset.mem_insert_self i s)).contDiffAt
      (analyticAt_sumFinset s g hs).contDiffAt, ih hs]

/-- Analytic continuations, not just formal coefficients, add across singleton rows. -/
theorem borelRowExpansion_of_singletons {n : ℕ} {L : ℝ}
    (row : Fin n → Row) (c : Fin n → ℕ → ℂ)
    (h : ∀ i, BorelRowExpansion L (fun _ : Fin 1 => row i) (c i)) :
    BorelRowExpansion L row (fun j => ∑ i, c i j) := by
  classical
  choose g hg he hc using h
  have ha : ∀ i, AnalyticAt ℂ (borelNormalized L (g i)) 0 := by
    intro i
    apply (analyticAt_borelU L).mul
    exact AnalyticAt.fun_comp (by rw [borelZ_zero]; exact hg i) (analyticAt_borelZ L)
  refine ⟨fun z => ∑ i, g i z, analyticAt_sumFinset _ _ (fun i _ => hg i), ?_, ?_⟩
  · have hh : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ i, g i (x : ℂ) =
        (rowSum (fun _ : Fin 1 => row i) x : ℂ) := Filter.eventually_all.2 he
    filter_upwards [hh] with x hx
    simp only [rowSum, Fin.sum_univ_one] at hx
    simp only [rowSum, Complex.ofReal_sum, hx]
  · intro j
    have hf : borelNormalized L (fun z => ∑ i, g i z) =
        fun z => ∑ i, borelNormalized L (g i) z := by
      funext z
      simp only [borelNormalized, Finset.mul_sum]
    rw [hf, iteratedDeriv_sumFinset _ _ (fun i _ => ha i)]
    simp only [hc, Finset.sum_mul, Finset.sum_div]

end HearingTetrahedra.Rigidity
