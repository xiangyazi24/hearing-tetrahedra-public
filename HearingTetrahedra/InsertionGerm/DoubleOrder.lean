import HearingTetrahedra.InsertionGerm.DoubleGap

/-!
# The sums of an order with two vanishing weights

The sum over the good gap vectors of an order with two vanishing weights is half of the sum in which
the first exceptional gap runs over the full line, plus half of the sum in which the second one
does, plus sums over regions and their reflections.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin (3 + 1) → V} {σ : Equiv.Perm (Fin 3)}

/-- The shifts of the lattice along some gaps. -/
def gapShift (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k) (N : ℕ) {d : ℕ}
    (e : Fin d → Fin (3 + 1)) (i : Fin d) : ℝ := originShift B N (e i)

/-- The sum of the values of a configuration over a region. -/
def gapRegion (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k) (k : Fin (3 + 1))
    (m N : ℕ) (c : Fin (3 + 1) → ℕ) {d : ℕ} (e : Fin d → Fin (3 + 1)) (H : Finset (Fin d)) : ℝ :=
  regionSum H (mesh N) (gapShift B N e) m (gapValue B k m N c e)

/-- The sum of the values of a configuration over a region and its reflection. -/
def gapPair (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k) (k : Fin (3 + 1)) (δ : ℕ)
    (m N : ℕ) (c : Fin (3 + 1) → ℕ) {d : ℕ} (e : Fin d → Fin (3 + 1)) (H : Finset (Fin d)) : ℝ :=
  boxPair δ H (mesh N) (gapShift B N e) m (gapValue B k m N c e)

namespace DoubleGap

variable {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k} {k f p q : Fin (3 + 1)}
  (D : DoubleGap B k f p q)

include D

/-- The good gap vectors with two short exceptional gaps. -/
theorem sum_short_short (ha : ∑ i, a i = 0) {J m N : ℕ} (hN : InBlock J m N) (hL : IsLarge B m N)
    {g h : ℕ} (hg : g ≤ m ^ 2) (hh : h ≤ m ^ 2) (hadm : Admissible σ (double p q m g h)) :
    mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g h), gapTerm a σ B.radius m N g' =
      Real.exp (-(g * B.slack p + h * B.slack q)) *
        (mesh N ^ 2 * gapRegion B k m N (double p q m g h) ![f] ∅) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.double_apply m g h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := D.ne
  have h5 := sum_goodFibre_eq_region (d := 1) ha D.weight_cut hN hL
    (D.isConfig_iff.mpr ⟨hadm, Or.inl hg, Or.inl hh⟩) ![f] (Function.injective_of_subsingleton _)
    (fun l => by
      rcases D.cover l with rfl | rfl | rfl | rfl
      · simp [k1.symm]
      · simp [k1.symm, h2]
      · have h6 : g ≠ m ^ 2 + 1 := by omega
        simp [h3, h6, k4]
      · have h6 : h ≠ m ^ 2 + 1 := by omega
        simp [h4, h6, k5]) (H := ∅) (fun i => by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      simpa using D.weight_full.ne')
  rw [D.sum_slack_eq] at h5
  rw [show mesh N ^ 3 = mesh N ^ 2 * mesh N ^ 1 by ring, mul_assoc, h5]
  exact mul_left_comm _ _ _

/-- The good gap vectors with a short first exceptional gap and a long second one. -/
theorem sum_short_long (ha : ∑ i, a i = 0) {J m N : ℕ} (hN : InBlock J m N) (hL : IsLarge B m N)
    {g : ℕ} (hg : g ≤ m ^ 2) (hs : B.slack q = 0)
    (hadm : Admissible σ (double p q m g (m ^ 2 + 1))) :
    mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g (m ^ 2 + 1)),
      gapTerm a σ B.radius m N g' = Real.exp (-(g * B.slack p)) *
        (mesh N * gapRegion B k m N (double p q m g (m ^ 2 + 1)) ![q, f] {0}) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.double_apply m g (m ^ 2 + 1)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := D.ne
  have h5 := sum_goodFibre_eq_region (d := 2) ha D.weight_cut hN hL
    (D.isConfig_iff.mpr ⟨hadm, Or.inl hg, Or.inr ⟨hs, rfl⟩⟩) ![q, f] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [k5, k5.symm])
    (fun l => by
      rcases D.cover l with rfl | rfl | rfl | rfl
      · simp [k1.symm, k3.symm]
      · simp [k1.symm, h2]
      · have h6 : g ≠ m ^ 2 + 1 := by omega
        simp [h3, h6, k4, k6.symm]
      · simp [k3.symm, h4]) (H := {0}) (fun i => by
      fin_cases i
      · simpa using D.weight_right
      · simpa using D.weight_full.ne')
  rw [D.sum_slack_eq, hs, mul_zero, add_zero] at h5
  rw [show mesh N ^ 3 = mesh N * mesh N ^ 2 by ring, mul_assoc, h5]
  exact mul_left_comm _ _ _

/-- The good gap vectors with two long exceptional gaps. -/
theorem sum_long_long (ha : ∑ i, a i = 0) {J m N : ℕ} (hN : InBlock J m N) (hL : IsLarge B m N)
    (hs : B.slack p = 0) (hs' : B.slack q = 0) :
    mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)),
      gapTerm a σ B.radius m N g' =
        gapRegion B k m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) ![p, q, f] {0, 1} := by
  obtain ⟨h1, h2, h3, h4⟩ := D.double_apply m (m ^ 2 + 1) (m ^ 2 + 1)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := D.ne
  have hadm : Admissible σ (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) :=
    admissible_of_ne_zero fun l => by
      simp only [double]
      split_ifs <;> omega
  have h5 := sum_goodFibre_eq_region (d := 3) ha D.weight_cut hN hL
    (D.isConfig_iff.mpr ⟨hadm, Or.inr ⟨hs, rfl⟩, Or.inr ⟨hs', rfl⟩⟩) ![p, q, f] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [k4, k4.symm, k5, k5.symm, k6, k6.symm])
    (fun l => by
      rcases D.cover l with rfl | rfl | rfl | rfl
      · simp [Fin.exists_fin_succ, k1.symm, k2.symm, k3.symm]
      · simp [Fin.exists_fin_succ, k1.symm, h2]
      · simp [Fin.exists_fin_succ, k2.symm, h3]
      · simp [Fin.exists_fin_succ, k3.symm, h4]) (H := {0, 1}) (fun i => by
      fin_cases i
      · simpa using D.weight_left
      · simpa using D.weight_right
      · simpa using D.weight_full.ne')
  rw [D.sum_slack_eq, hs, hs', mul_zero, add_zero, neg_zero, Real.exp_zero, one_mul] at h5
  exact h5

open Classical in
/-- **The sums over the boxes of a frame** as sums over regions. -/
theorem boxTotal_eq (F : NormalFrame a σ k p 2) (hF : ∀ i, (F.gap i : Fin (3 + 1)) = ![q, f] i)
    {m N : ℕ} (hN : 0 < N) :
    F.boxTotal B m N (((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k q) =
      ∑ g ∈ range (m ^ 2 + 1), (if Admissible σ (slice p m g) then Real.exp (-(g * B.slack p)) *
        (mesh N * gapRegion B k m N (double p q m g (m ^ 2 + 1)) ![q, f] ∅) else 0) +
      if B.slack p = 0 then
        gapRegion B k m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) ![p, q, f] {0} else 0 := by
  have hx := mesh_pos hN
  have hbox : F.box B m N = boxPoints (mesh N) (gapShift B N ![q, f]) m ∅ := by
    simp only [NormalFrame.box, hF]
    rfl
  have hdir (i : Fin 2) : F.dir i = cutDirection a σ k (![q, f] i) := by
    rw [NormalFrame.dir, hF]
  have hval (s : Fin (3 + 1) → ℕ) (g : ℝ) (h : Fin 2 → ℤ) :
      F.value B m N s (((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k q) g h =
        configValue (m ^ 2) a s (cutDrift B k) (shortLength 3 (m ^ 2)) N
          (∑ i, (mesh N * (h i + gapShift B N ![q, f] i)) • cutDirection a σ k (![q, f] i) +
            mesh N • (g • cutDirection a σ k p +
              ((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k q)) := by
    simp only [NormalFrame.value, hdir, hF]
    rfl
  rw [NormalFrame.boxTotal]
  congr 1
  · refine sum_congr rfl fun g _ => if_congr Iff.rfl ?_ rfl
    rw [show mesh N ^ (2 + 1) = mesh N * mesh N ^ 2 by ring, mul_assoc]
    simp only [hval, hbox, NormalFrame.places, slice_eq_double p q, gapRegion, regionSum, gapValue,
      D.configShift_eq]
  · refine if_congr Iff.rfl ?_ rfl
    have hr : gapShift B N ![p, q, f] 0 = 0 := by
      simp [gapShift, originShift, D.weight_left]
    rw [gapRegion, regionSum, sum_boxPoints_cons hx _ hr (Nat.cast_nonneg m), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [hbox]
    refine sum_congr rfl fun h _ => ?_
    rw [hval, gapValue, D.configShift_eq, NormalFrame.places, slice_eq_double p q,
      Fin.sum_univ_succ (n := 2), hr]
    congr 1
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, gapShift]
    push_cast
    module

/-- Exchange of the two long exceptional gaps. -/
theorem gapRegion_exchange {m N : ℕ} (hN : 0 < N) :
    gapRegion B k m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) ![p, q, f] {1} =
      gapRegion B k m N (double q p m (m ^ 2 + 1) (m ^ 2 + 1)) ![q, p, f] {0} := by
  have hv (i : Fin 3) : ![p, q, f] (Equiv.swap (0 : Fin 3) 1 i) = ![q, p, f] i := by
    fin_cases i <;> rfl
  rw [gapRegion, gapRegion, regionSum_perm (mesh_pos hN) (Equiv.swap (0 : Fin 3) 1) {1} {0}
    (by decide) _ _ _ (gapValue B k m N (double q p m (m ^ 2 + 1) (m ^ 2 + 1)) ![q, p, f])]
  · congr 1
    funext i
    rw [gapShift, gapShift, hv]
  · intro y
    rw [gapValue, gapValue, D.double_symm]
    congr 2
    rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1) fun i =>
      y i • cutDirection a σ k (![p, q, f] i)]
    exact sum_congr rfl fun i _ => by rw [hv]

end DoubleGap

end HearingTetrahedra.InsertionGerm
