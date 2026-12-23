import HearingTetrahedra.InsertionGerm.DriftRecords
import HearingTetrahedra.BridgeGerm.LocalLimit

/-!
# Factorization of the mean record over separated clusters

Labels whose windows are disjoint see independent parts of the short path.  The mean record is
therefore the product of the mean records of the clusters.  The labels which are visited after a
cluster change the drift on its windows.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

omit [FiniteDimensional ℝ V] in
/-- The drift on the window of a label in terms of the labels of its cluster. -/
theorem meanShift_cluster {κ : Type*} [DecidableEq κ] (c : I → κ) (a : I → V) {S : I → ℕ} {K : ℕ}
    (hsep : ∀ i j, c i ≠ c j → S i + K + 1 ≤ S j ∨ S j + K + 1 ≤ S i) {θ w : V} (i : I)
    (hw : w = θ + ∑ j, if c j ≠ c i ∧ S i < S j then a j else 0) {u : ℝ} (hu : -K ≤ u ∧ u ≤ 1) :
    meanShift a S i u + 2 * u * ⟪θ, a i⟫ =
      meanShift (fun j : {j // c j = c i} => a j) (fun j => S j) ⟨i, rfl⟩ u + 2 * u * ⟪w, a i⟫ := by
  have h1 (j : I) : 2 * (min (S j : ℝ) (S i + u) - min (S j : ℝ) (S i)) * ⟪a j, a i⟫ =
      (if c j = c i then 2 * (min (S j : ℝ) (S i + u) - min (S j : ℝ) (S i)) * ⟪a j, a i⟫ else 0) +
        2 * u * ⟪if c j ≠ c i ∧ S i < S j then a j else 0, a i⟫ := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    by_cases h : c j = c i
    · simp [h]
    · rw [if_neg h, zero_add]
      rcases hsep i j (Ne.symm h) with h2 | h2
      · have h3 : (S i : ℝ) + K + 1 ≤ S j := by exact_mod_cast h2
        rw [if_pos ⟨h, by omega⟩, min_eq_right (by linarith), min_eq_right (by linarith)]
        ring
      · have h3 : (S j : ℝ) + K + 1 ≤ S i := by exact_mod_cast h2
        rw [if_neg fun h4 => by omega, min_eq_left (by linarith), min_eq_left (by linarith),
          inner_zero_left]
        ring
  have h2 : ∑ j, (if c j = c i then
      2 * (min (S j : ℝ) (S i + u) - min (S j : ℝ) (S i)) * ⟪a j, a i⟫ else 0) =
        meanShift (fun j : {j // c j = c i} => a j) (fun j => S j) ⟨i, rfl⟩ u := by
    rw [← sum_filter, meanShift]
    exact sum_subtype _ (fun j => by simp) _
  rw [meanShift, sum_congr rfl fun j _ => h1 j, sum_add_distrib, h2, ← mul_sum, ← sum_inner, hw,
    inner_add_left]
  ring

/-- **Factorization over separated clusters.** -/
theorem lintegral_shortRecord_cluster {κ : Type*} [Fintype κ] [DecidableEq κ] (c : I → κ)
    (a : I → V) {S : I → ℕ} {K : ℕ} (hS : ∀ i, K ≤ S i)
    (hsep : ∀ i j, c i ≠ c j → S i + K + 1 ≤ S j ∨ S j + K + 1 ≤ S i) (θ : V) (w : κ → V)
    (hw : ∀ i, w (c i) = θ + ∑ j, if c j ≠ c i ∧ S i < S j then a j else 0) :
    ∫⁻ ω, shortRecord K a S θ ω ∂bridgeProb V =
      ∏ x, ∫⁻ ω, shortRecord K (fun i : {i // c i = x} => a i) (fun i => S i) (w x) ω
        ∂bridgeProb V := by
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hT (i : I) : (K : ℝ) ≤ S i := by exact_mod_cast hS i
  have hpos (i : I) (p : Fin (K + 1) × UnitTime) : 0 ≤ (S i : ℝ) + offset K p := by
    linarith [(offset_bounds p).1, hT i]
  let G : ∀ x : κ, ({i // c i = x} × (Fin (K + 1) × UnitTime) → ℝ) → ℝ≥0∞ := fun x y =>
    ∏ i : {i // c i = x}, windowRecord K fun p => y (i, p) +
      meanShift (fun i : {i // c i = x} => a i) (fun i => S i) i (offset K p) +
        2 * offset K p * ⟪w x, a i⟫
  have hG (x) : Measurable (G x) := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_windowRecord K).comp (measurable_pi_lambda _ fun p => by fun_prop)
  have hind := iIndepFun_noise (timeBasis V)
    (fun x (s : {i // c i = x} × (Fin (K + 1) × UnitTime)) => shortIncrement K a S s.1 s.2)
    fun x y hxy s r => by
      have h1 : c s.1 ≠ c r.1 := by rw [s.1.2, r.1.2]; exact hxy
      have h2 : (K : ℝ) + 1 ≤ |(S s.1 : ℝ) - S r.1| := by
        rcases hsep _ _ h1 with h | h
        · have h3 : (S s.1 : ℝ) + K + 1 ≤ S r.1 := by exact_mod_cast h
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        · have h3 : (S r.1 : ℝ) + K + 1 ≤ S s.1 := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
      rw [shortIncrement, shortIncrement, inner_increment_increment (hK.trans (hT _)) (hpos _ _)
        (hK.trans (hT _)) (hpos _ _), overlap_eq_zero_of_separated (offset_bounds s.2).1
          (offset_bounds s.2).2 (offset_bounds r.2).1 (offset_bounds r.2).2 hK h2]
      ring
  have h := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (hind.comp G hG) fun x =>
    (hG x).comp (measurable_pi_lambda _ fun s => measurable_noise _ _)
  refine Eq.trans (lintegral_congr fun ω => ?_) h
  rw [shortRecord, ← Fintype.prod_fiberwise c]
  refine prod_congr rfl fun x _ => prod_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  congr 1
  funext p
  rw [shortPath, add_assoc, meanShift_cluster c a hsep i (hw i) (offset_bounds p), ← add_assoc]

/-- The mean record is invariant under relabelling. -/
theorem lintegral_shortRecord_equiv {J : Type*} [Fintype J] (e : J ≃ I) (K : ℕ) (a : I → V)
    (S : I → ℕ) (θ : V) : ∫⁻ ω, shortRecord K (fun j => a (e j)) (fun j => S (e j)) θ ω
      ∂bridgeProb V = ∫⁻ ω, shortRecord K a S θ ω ∂bridgeProb V := by
  refine lintegral_congr fun ω => ?_
  rw [shortRecord, shortRecord, ← Equiv.prod_comp e]
  refine prod_congr rfl fun j _ => ?_
  congr 1
  funext p
  have h : meanShift (fun j => a (e j)) (fun j => S (e j)) j (offset K p) =
      meanShift a S (e j) (offset K p) := Equiv.sum_comp e fun i =>
    2 * (min (S i : ℝ) (S (e j) + offset K p) - min (S i : ℝ) (S (e j))) * ⟪a i, a (e j)⟫
  rw [shortPath, shortPath, h]
  rfl

/-- The mean record of a single label at its critical drift. -/
theorem lintegral_shortRecord_single {J : Type*} [Fintype J] [Unique J] {K : ℕ} (b : J → V)
    {T : J → ℕ} (hT : K ≤ T default) {w : V} (hw : 2 * ⟪w, b default⟫ = -‖b default‖ ^ 2) :
    ∫⁻ ω, shortRecord K b T w ω ∂bridgeProb V = windowConst K (b default) := by
  borelize V
  have h := lintegral_prod_windowRecord_increment (K := K) b (fun j => (T j : ℝ))
    (fun j => by rw [Subsingleton.elim j default]; exact_mod_cast hT)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  rw [Fintype.prod_unique] at h
  rw [← h]
  refine lintegral_congr fun ω => prod_congr rfl fun j _ => ?_
  rw [Subsingleton.elim j default]
  congr 1
  funext p
  have h1 : meanShift b T default (offset K p) =
      2 * (min (T default : ℝ) (T default + offset K p) - T default) * ‖b default‖ ^ 2 := by
    rw [meanShift, Fintype.sum_unique, min_self, real_inner_self_eq_norm_sq]
  rw [shortPath, h1, shortIncrement]
  rcases le_total 0 (offset K p) with h2 | h2
  · rw [min_eq_left (by linarith), abs_of_nonneg h2]
    linear_combination offset K p * hw
  · rw [min_eq_right (by linarith), abs_of_nonpos h2]
    linear_combination offset K p * hw

variable [DecidableEq I]

/-- **The mean record with one pair of neighbouring labels.**  All other labels are separated and
have their critical drift. -/
theorem recordMean_pair {K : ℕ} (a : I → V) {S : I → ℕ} (hS : ∀ i, K ≤ S i) {p q : I}
    (hpq : p ≠ q) (hsep : ∀ i j, i ≠ j → ¬(i = p ∧ j = q) → ¬(i = q ∧ j = p) →
      S i + K + 1 ≤ S j ∨ S j + K + 1 ≤ S i) (θ w : V)
    (hw : ∀ i, i = p ∨ i = q → w = θ + ∑ j, if (j ≠ p ∧ j ≠ q) ∧ S i < S j then a j else 0)
    (hcrit : ∀ i, i ≠ p → i ≠ q →
      2 * ⟪θ + ∑ j, (if S i < S j then a j else 0), a i⟫ = -‖a i‖ ^ 2) :
    recordMean K a S θ = recordMean K ![a p, a q] ![S p, S q] w *
      ∏ i ∈ (univ.erase p).erase q, (windowConst K (a i)).toReal := by
  let c : I → I := fun i => if i = q then p else i
  have hcq : c q = p := if_pos rfl
  have hc {i : I} (hi : i ≠ q) : c i = i := if_neg hi
  have hne {i j : I} (h : c i ≠ c j) : i ≠ j ∧ ¬(i = p ∧ j = q) ∧ ¬(i = q ∧ j = p) := by
    refine ⟨fun h1 => h (h1 ▸ rfl), ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact h (by rw [hcq, hc hpq])
    · rintro ⟨rfl, rfl⟩
      exact h (by rw [hcq, hc hpq])
  let u : I → V := fun x => if x = p then w else θ + ∑ j, if S x < S j then a j else 0
  have hu (i : I) : u (c i) = θ + ∑ j, if c j ≠ c i ∧ S i < S j then a j else 0 := by
    by_cases hi : i = p ∨ i = q
    · have h1 : c i = p := by
        rcases hi with rfl | rfl
        · exact hc hpq
        · exact hcq
      have h2 : u (c i) = w := by rw [h1]; exact if_pos rfl
      rw [h2, hw i hi]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      have h3 : (c j ≠ c i) ↔ (j ≠ p ∧ j ≠ q) := by
        rw [h1]
        by_cases hj : j = q
        · simp [hj, hcq]
        · simp [hc hj, hj]
      simp only [h3]
    · push Not at hi
      have h2 : u (c i) = θ + ∑ j, if S i < S j then a j else 0 := by
        rw [hc hi.2]
        exact if_neg hi.1
      rw [h2]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : S i < S j
      · have h3 : c j ≠ c i := by
          rw [hc hi.2]
          by_cases hj : j = q
          · rw [hj, hcq]
            exact Ne.symm hi.1
          · rw [hc hj]
            rintro rfl
            exact lt_irrefl _ hij
        rw [if_pos hij, if_pos ⟨h3, hij⟩]
      · rw [if_neg hij, if_neg fun h => hij h.2]
  have hmain := lintegral_shortRecord_cluster c a hS
    (fun i j h => hsep i j (hne h).1 (hne h).2.1 (hne h).2.2) θ u hu
  rw [← mul_prod_erase _ _ (mem_univ p), ← mul_prod_erase _ _ (mem_erase.mpr
    ⟨hpq.symm, mem_univ q⟩)] at hmain
  -- the empty cluster
  have hempty : IsEmpty {i // c i = q} := ⟨fun i => by
    obtain ⟨i, hi⟩ := i
    by_cases h : i = q
    · rw [h, hcq] at hi
      exact hpq hi
    · rw [hc h] at hi
      exact h hi⟩
  have h1 : ∫⁻ ω, shortRecord K (fun i : {i // c i = q} => a i) (fun i => S i) (u q) ω
      ∂bridgeProb V = 1 := by
    simp [shortRecord]
  -- the pair
  let e : Fin 2 ≃ {i // c i = p} := Equiv.ofBijective
    ![⟨p, hc hpq⟩, ⟨q, hcq⟩] (by
      refine ⟨fun x y h => ?_, fun i => ?_⟩
      · fin_cases x <;> fin_cases y <;> first
          | rfl
          | exact absurd (congrArg Subtype.val h) hpq
          | exact absurd (congrArg Subtype.val h) hpq.symm
      · obtain ⟨i, hi⟩ := i
        by_cases h : i = q
        · exact ⟨1, Subtype.ext h.symm⟩
        · rw [hc h] at hi
          exact ⟨0, Subtype.ext hi.symm⟩)
  have h2 : ∫⁻ ω, shortRecord K (fun i : {i // c i = p} => a i) (fun i => S i) (u p) ω
      ∂bridgeProb V = ∫⁻ ω, shortRecord K ![a p, a q] ![S p, S q] w ω ∂bridgeProb V := by
    rw [← lintegral_shortRecord_equiv e, show u p = w from if_pos rfl]
    have h3 : (fun j => a (e j)) = ![a p, a q] := by
      funext j
      fin_cases j <;> rfl
    have h4 : (fun j => S (e j)) = ![S p, S q] := by
      funext j
      fin_cases j <;> rfl
    rw [h3, h4]
  -- the single labels
  have h3 (x : I) (hx : x ∈ (univ.erase p).erase q) :
      ∫⁻ ω, shortRecord K (fun i : {i // c i = x} => a i) (fun i => S i) (u x) ω ∂bridgeProb V =
        windowConst K (a x) := by
    have hxq : x ≠ q := (mem_erase.mp hx).1
    have hxp : x ≠ p := (mem_erase.mp (mem_erase.mp hx).2).1
    let : Unique {i // c i = x} := ⟨⟨⟨x, hc hxq⟩⟩, fun i => by
      obtain ⟨i, hi⟩ := i
      refine Subtype.ext ?_
      by_cases h : i = q
      · rw [h, hcq] at hi
        exact absurd hi.symm hxp
      · rw [hc h] at hi
        exact hi⟩
    refine lintegral_shortRecord_single _ (hS x) ?_
    rw [show u x = _ from if_neg hxp]
    exact hcrit x hxp hxq
  rw [h1, one_mul, h2, prod_congr rfl h3] at hmain
  rw [recordMean, hmain, ENNReal.toReal_mul, ENNReal.toReal_prod]
  rfl

end HearingTetrahedra.InsertionGerm
