import HearingTetrahedra.InsertionGerm.OrderReduction
import HearingTetrahedra.InsertionGerm.ParityConfig
import HearingTetrahedra.InsertionGerm.RegionSum

/-!
# Orders with two vanishing weights

In an order of three labels with two vanishing weights the good gap vectors are described by the two
exceptional gaps.  Their sums are sums over boxes with at most two half-lines.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

section Fibre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The value of a configuration at a point given by coordinates along some gaps. -/
def gapValue (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (m N : ℕ) (c : Fin (n + 1) → ℕ) {d : ℕ} (e : Fin d → Fin (n + 1)) (y : Fin d → ℝ) : ℝ :=
  configValue (m ^ 2) a (place σ k (m ^ 2) c) (cutDrift B k) (shortLength n (m ^ 2)) N
    (∑ i, y i • cutDirection a σ k (e i) + mesh N • configShift B k c)

/-- **The sum over the good gap vectors of a configuration** as a sum over a region. -/
theorem sum_goodFibre_eq_region (ha : ∑ i, a i = 0)
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {k : Fin (n + 1)}
    (hk : 0 < B.weight k) {J m N : ℕ} (hN : InBlock J m N) (hL : IsLarge B m N)
    {c : Fin (n + 1) → ℕ} (hc : IsConfig B k m c) {d : ℕ} (e : Fin d → Fin (n + 1))
    (he : Function.Injective e) (hfree : ∀ l, (l ≠ k ∧ c l = m ^ 2 + 1) ↔ ∃ i, e i = l)
    {H : Finset (Fin d)} (hH : ∀ i, i ∈ H ↔ B.weight (e i) = 0) :
    mesh N ^ d * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      Real.exp (-∑ l, c l * B.slack l) *
        regionSum H (mesh N) (fun i => originShift B N (e i)) m (gapValue B k m N c e) := by
  classical
  have hmem (l) : l ∈ freeGaps k m c ↔ ∃ i, e i = l := by
    rw [← hfree]
    simp [freeGaps]
  let E : Fin d ≃ freeGaps k m c :=
    Equiv.ofBijective (fun i => ⟨e i, (hmem _).mpr ⟨i, rfl⟩⟩)
      ⟨fun i j h => he (congrArg Subtype.val h), fun l => by
        obtain ⟨i, hi⟩ := (hmem l).mp l.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have h1 := sum_goodFibre hN hL hk hc E fun h =>
    gapValue B k m N c e fun i => mesh N * (h i + originShift B N (e i))
  have h2 : (freeBox B (fun i => (E i : Fin (n + 1))) J m).points N =
      boxPoints (mesh N) (fun i => originShift B N (e i)) m H := by
    change boxPoints _ _ _ (univ.filter fun i => B.weight (e i) = 0) = _
    congr 1
    ext i
    rw [mem_filter, hH]
    exact and_iff_right (mem_univ i)
  rw [h2] at h1
  have h3 : ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      Real.exp (-∑ l, c l * B.slack l) * ∑ g ∈ goodFibre B k m N c, gapValue B k m N c e fun i =>
        mesh N * (((g (E i) - origin B m N (E i) : ℤ) : ℝ) + originShift B N (e i)) := by
    rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [gapTerm_eq_configValue (J := J) ha hL hk E hg]
    rfl
  rw [h3, h1, regionSum]
  ring

/-- **Parity of the sums of a configuration.** -/
theorem exists_parityApprox_gapValue (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) {d : ℕ}
    (e : Fin d → Fin (n + 1)) (he : Function.Injective e) (hek : ∀ i, e i ≠ k)
    {H : Finset (Fin d)} (hH : ∀ i ∈ H, B.weight (e i) = 0) (J : ℕ) :
    ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, ∀ (c : Fin (n + 1) → ℕ) (δ : ℕ),
      (∀ l, c l ≤ m ^ 2 + 1) → ParityApprox δ J m (Λ m) fun N =>
        boxPair δ H (mesh N) (fun i => originShift B N (e i)) m (gapValue B k m N c e) := by
  classical
  have hsq : Moderate fun m => (m : ℝ) ^ 2 + 1 := (moderate_id.pow 2).add (moderate_const 1)
  let D : ℝ := ∑ l, ‖cutDirection a σ k l‖
  have hdir : LinearIndependent ℝ fun i => cutDirection a σ k (e i) :=
    (linearIndependent_cutDirection (σ := σ) ha hb k).comp
      (fun i => (⟨e i, hek i⟩ : {l // l ≠ k})) fun i j h =>
        he (congrArg (fun x : {l // l ≠ k} => (x : Fin (n + 1))) h)
  obtain ⟨Λ, m₀, hΛ, h⟩ := exists_parityApprox_config a (cutDrift B k) hdir H J
    (A := fun m => ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1)) (Q := fun m => ((m : ℝ) ^ 2 + 1) * D)
    ((moderate_const _).mul hsq) (hsq.mul (moderate_const _))
  refine ⟨Λ, m₀, hΛ, fun m hm c δ hc => ?_⟩
  refine h m hm (m ^ 2) (shortLength n (m ^ 2)) (place σ k (m ^ 2) c) (configShift B k c) δ
    (fun N i => originShift B N (e i)) (fun N => ⟨fun i => sub_nonneg.mpr (Int.le_ceil _),
      fun i => ?_⟩) (fun N i hi => ?_) (by rw [shortLength]; positivity)
      (le_of_eq (by rw [shortLength]; push_cast; ring)) ?_
  · have := (Int.ceil_lt_add_one (N * B.weight (e i) : ℝ)).le
    simp only [originShift, Pi.one_apply]
    linarith
  · simp [originShift, hH i hi]
  · rw [configShift, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact_mod_cast hc l
    · rw [norm_zero]
      positivity

/-- Gap vectors without zeros are admissible. -/
theorem admissible_of_ne_zero {c : Fin (n + 1) → ℕ} (hc : ∀ l, c l ≠ 0) : Admissible σ c := by
  refine ⟨fun i j hij h => absurd (h j.castSucc (by simpa using hij) (by simp)) (hc _),
    fun j => ⟨Fin.last n, by simp, hc _⟩⟩

end Fibre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin (3 + 1) → V} {σ : Equiv.Perm (Fin 3)}

/-- An order of three labels in which two gaps have weight zero. -/
structure DoubleGap (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (k f p q : Fin (3 + 1)) : Prop where
  /-- There are no other gaps. -/
  cover : ∀ l, l = k ∨ l = f ∨ l = p ∨ l = q
  /-- The gaps are different. -/
  nodup : [k, f, p, q].Nodup
  /-- The cut gap has positive weight. -/
  weight_cut : 0 < B.weight k
  /-- The full gap has positive weight. -/
  weight_full : 0 < B.weight f
  /-- The first exceptional gap has weight zero. -/
  weight_left : B.weight p = 0
  /-- The second exceptional gap has weight zero. -/
  weight_right : B.weight q = 0

/-- The configuration with prescribed exceptional gaps. -/
def double (p q : Fin (3 + 1)) (m g h : ℕ) (l : Fin (3 + 1)) : ℕ :=
  if l = p then g else if l = q then h else m ^ 2 + 1

/-- A slice as a configuration with a long second gap. -/
theorem slice_eq_double (p q : Fin (3 + 1)) (m g : ℕ) :
    slice p m g = double p q m g (m ^ 2 + 1) := by
  funext l
  simp only [slice, double, ite_self]

namespace DoubleGap

variable {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k} {k f p q : Fin (3 + 1)}
  (D : DoubleGap B k f p q)

include D

omit [FiniteDimensional ℝ V] in
/-- The gaps are pairwise different. -/
theorem ne : k ≠ f ∧ k ≠ p ∧ k ≠ q ∧ f ≠ p ∧ f ≠ q ∧ p ≠ q := by
  have h := D.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  tauto

omit [FiniteDimensional ℝ V] in
/-- The exceptional gaps may be exchanged. -/
theorem symm : DoubleGap B k f q p where
  cover l := by
    rcases D.cover l with h | h | h | h <;> simp [h]
  nodup := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := D.ne
    simp [h1, h2, h3, h4, h5, h6.symm]
  weight_cut := D.weight_cut
  weight_full := D.weight_full
  weight_left := D.weight_right
  weight_right := D.weight_left

omit [FiniteDimensional ℝ V] in
/-- The values of a configuration at the four gaps. -/
theorem double_apply (m g h : ℕ) : double p q m g h k = m ^ 2 + 1 ∧
    double p q m g h f = m ^ 2 + 1 ∧ double p q m g h p = g ∧ double p q m g h q = h := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := D.ne
  simp [double, h2, h3, h4, h5, h6.symm]

omit [FiniteDimensional ℝ V] in
/-- Exchange of the exceptional gaps. -/
theorem double_symm (m g h : ℕ) : double q p m h g = double p q m g h := by
  obtain ⟨-, -, -, -, -, h6⟩ := D.ne
  funext l
  simp only [double]
  by_cases h1 : l = p
  · rw [if_pos h1, if_neg fun h2 => h6 (h1.symm.trans h2), if_pos h1]
  · simp only [h1, if_false]

omit [FiniteDimensional ℝ V] in
/-- Sums over the gaps. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (φ : Fin (3 + 1) → M) :
    ∑ l, φ l = φ k + (φ f + (φ p + φ q)) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := D.ne
  have h7 : (univ : Finset (Fin (3 + 1))) = {k, f, p, q} := by
    ext l
    simpa using D.cover l
  rw [h7, sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]),
    sum_insert (by simp [h6]), sum_singleton]

omit [FiniteDimensional ℝ V] in
/-- The displacement of a configuration. -/
theorem configShift_eq (m g h : ℕ) : configShift B k (double p q m g h) =
    (g : ℝ) • cutDirection a σ k p + (h : ℝ) • cutDirection a σ k q := by
  obtain ⟨-, -, h3, h4⟩ := D.double_apply m g h
  rw [configShift, D.sum_eq, if_neg D.weight_cut.ne', if_neg D.weight_full.ne',
    if_pos D.weight_left, if_pos D.weight_right, h3, h4, zero_add, zero_add]

omit [FiniteDimensional ℝ V] in
/-- The cost of a configuration. -/
theorem sum_slack_eq (m g h : ℕ) : ∑ l, (double p q m g h l : ℝ) * B.slack l =
    g * B.slack p + h * B.slack q := by
  obtain ⟨-, -, h3, h4⟩ := D.double_apply m g h
  rw [D.sum_eq, h3, h4, B.slack_eq_zero D.weight_cut, B.slack_eq_zero D.weight_full, mul_zero,
    mul_zero, zero_add, zero_add]

omit [FiniteDimensional ℝ V] in
/-- The configurations of the order. -/
theorem isConfig_iff {m g h : ℕ} : IsConfig B k m (double p q m g h) ↔
    Admissible σ (double p q m g h) ∧ (g ≤ m ^ 2 ∨ B.slack p = 0 ∧ g = m ^ 2 + 1) ∧
      (h ≤ m ^ 2 ∨ B.slack q = 0 ∧ h = m ^ 2 + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.double_apply m g h
  obtain ⟨-, k2, k3, -, -, -⟩ := D.ne
  refine and_congr_right fun _ => ⟨fun h5 => ?_, fun h5 => ⟨h1, fun l hl => ?_⟩⟩
  · have h6 := h5.2 p k2.symm
    have h7 := h5.2 q k3.symm
    rw [h3] at h6
    rw [h4] at h7
    exact ⟨h6.imp_left And.right, h7.imp_left And.right⟩
  · rcases D.cover l with rfl | rfl | rfl | rfl
    · exact absurd rfl hl
    · exact Or.inr ⟨B.slack_eq_zero D.weight_full, h2⟩
    · rw [h3]
      exact h5.1.imp_left fun h6 => ⟨D.weight_left, h6⟩
    · rw [h4]
      exact h5.2.imp_left fun h6 => ⟨D.weight_right, h6⟩

omit [FiniteDimensional ℝ V] in
/-- Configurations are determined by the exceptional gaps. -/
theorem eq_double {m : ℕ} {c : Fin (3 + 1) → ℕ} (hc : IsConfig B k m c) :
    c = double p q m (c p) (c q) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.double_apply m (c p) (c q)
  funext l
  rcases D.cover l with rfl | rfl | rfl | rfl
  · rw [h1, hc.2.1]
  · rw [h2]
    exact ((hc.2.2 _ D.ne.1.symm).resolve_left fun h => D.weight_full.ne' h.1).2
  · exact h3.symm
  · exact h4.symm

omit [FiniteDimensional ℝ V] in
/-- **The sum over all configurations** as a double sum over the exceptional gaps. -/
theorem sum_goodFibre_eq {m N : ℕ} (hL : IsLarge B m N) (φ : (Fin (3 + 1) → ℕ) → ℝ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (3 + 1) => range (m ^ 2 + 2)),
        mesh N ^ 3 * ∑ g ∈ goodFibre B k m N c, φ g =
      ∑ g ∈ range (m ^ 2 + 2), ∑ h ∈ range (m ^ 2 + 2),
        mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g h), φ g' := by
  classical
  rw [← sum_product']
  have hinj : Function.Injective fun x : ℕ × ℕ => double p q m x.1 x.2 := fun x y h => by
    obtain ⟨-, -, h3, h4⟩ := D.double_apply m x.1 x.2
    obtain ⟨-, -, h5, h6⟩ := D.double_apply m y.1 y.2
    exact Prod.ext (h3.symm.trans ((congrFun h p).trans h5))
      (h4.symm.trans ((congrFun h q).trans h6))
  refine Eq.trans (Eq.symm ?_) (Finset.sum_map (range (m ^ 2 + 2) ×ˢ range (m ^ 2 + 2))
    ⟨fun x : ℕ × ℕ => double p q m x.1 x.2, hinj⟩
      fun c => mesh N ^ 3 * ∑ g ∈ goodFibre B k m N c, φ g)
  refine Finset.sum_subset (fun c hc => ?_) fun c hc hc' => ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    have hx1 := mem_range.mp hx1
    have hx2 := mem_range.mp hx2
    refine Fintype.mem_piFinset.mpr fun l => mem_range.mpr ?_
    simp only [Function.Embedding.coeFn_mk, double]
    split_ifs <;> omega
  · rw [goodFibre_eq_empty_of_not_isConfig hL D.weight_cut fun h => hc' ?_, sum_empty, mul_zero]
    have hc := Fintype.mem_piFinset.mp hc
    exact Finset.mem_map.mpr ⟨(c p, c q), mem_product.mpr ⟨hc p, hc q⟩, (D.eq_double h).symm⟩

end DoubleGap

end HearingTetrahedra.InsertionGerm
