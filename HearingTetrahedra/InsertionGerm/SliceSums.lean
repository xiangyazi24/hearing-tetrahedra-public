import HearingTetrahedra.InsertionGerm.OrderSlices

/-!
# Slices as sums over complete lattices

The good gap vectors of a slice are the points of a box in a lattice of codimension one.  For the
slice with a long exceptional gap there is in addition a sum over a half-line.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- An enumeration of the gaps along full lines with a unit normal of their directions. -/
structure NormalFrame (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) (k l₀ : Fin (n + 1))
    (d : ℕ) where
  /-- The gaps along full lines. -/
  gap : Fin d ≃ fullGaps k l₀
  /-- The number of gaps. -/
  dim : n = d + 1
  /-- The unit normal. -/
  normal : V
  /-- The normal has length one. -/
  norm_normal : ‖normal‖ = 1
  /-- The normal is orthogonal to the directions of the full lines. -/
  inner_normal : ∀ i, ⟪cutDirection a σ k (gap i), normal⟫ = 0
  /-- The exceptional direction points to the positive side. -/
  height_pos : 0 < ⟪cutDirection a σ k l₀, normal⟫

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

/-- The directions of the full lines. -/
def dir (i : Fin d) : V := cutDirection a σ k (F.gap i)

/-- The height of the exceptional direction. -/
def height : ℝ := ⟪cutDirection a σ k l₀, F.normal⟫

omit [FiniteDimensional ℝ V] in
/-- The gaps along full lines are different from the cut gap and the exceptional gap. -/
theorem gap_ne (i : Fin d) : (F.gap i : Fin (n + 1)) ≠ k ∧ (F.gap i : Fin (n + 1)) ≠ l₀ := by
  exact (mem_filter.mp (F.gap i).2).2

omit [FiniteDimensional ℝ V] in
/-- The directions of the full lines are independent. -/
theorem linearIndependent_dir (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) : LinearIndependent ℝ F.dir :=
  (linearIndependent_cutDirection (σ := σ) ha hb k).comp
    (fun i => (⟨F.gap i, (F.gap_ne i).1⟩ : {l // l ≠ k})) fun _ _ h =>
      F.gap.injective (Subtype.ext (congrArg (fun x : {l // l ≠ k} => (x : Fin (n + 1))) h))

/-- The points of the box of the full lines. -/
def box (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m N : ℕ) :
    Finset (Fin d → ℤ) :=
  boxPoints (mesh N) (fun i => originShift B N (F.gap i)) m ∅

/-- The value of a configuration with the given places at a point of the box and a multiple of the
exceptional direction, displaced by a further vector. -/
def value (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m N : ℕ)
    (S : Fin (n + 1) → ℕ) (u : V) (g : ℝ) (h : Fin d → ℤ) : ℝ :=
  configValue (m ^ 2) a S (cutDrift B k) (shortLength n (m ^ 2)) N
    (∑ i, (mesh N * (h i + originShift B N (F.gap i))) • F.dir i +
      mesh N • (g • cutDirection a σ k l₀ + u))

/-- **Slices with a short exceptional gap.** -/
theorem slice_sum_eq (ha : ∑ i, a i = 0)
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (hk : 0 < B.weight k)
    (hw₀ : B.weight l₀ = 0) (hw : ∀ l ≠ l₀, 0 < B.weight l) {J m N : ℕ} (hN : InBlock J m N)
    (hL : IsLarge B m N) {g : ℕ} (hg : g ≤ m ^ 2) (hc : IsConfig B k m (slice l₀ m g)) :
    mesh N ^ n * ∑ g' ∈ goodFibre B k m N (slice l₀ m g), gapTerm a σ B.radius m N g' =
      Real.exp (-(g * B.slack l₀)) * (mesh N ^ (d + 1) * ∑ h ∈ F.box B m N,
        F.value B m N (place σ k (m ^ 2) (slice l₀ m g)) 0 g h) := by
  classical
  let e : Fin d ≃ freeGaps k m (slice l₀ m g) :=
    F.gap.trans (Equiv.subtypeEquivRight fun l => by rw [freeGaps_slice hg])
  have he (i) : (e i : Fin (n + 1)) = F.gap i := rfl
  have h1 := sum_goodFibre hN hL hk hc e
    (F.value B m N (place σ k (m ^ 2) (slice l₀ m g)) 0 g)
  have hH : (univ.filter fun i => B.weight (e i : Fin (n + 1)) = 0) = ∅ :=
    filter_eq_empty_iff.mpr fun i _ => (hw _ (F.gap_ne i).2).ne'
  have h2 : (freeBox B (fun i => (e i : Fin (n + 1))) J m).points N = F.box B m N := by
    change boxPoints _ _ _ (univ.filter fun i => B.weight (e i : Fin (n + 1)) = 0) = _
    rw [hH]
    rfl
  rw [h2] at h1
  have h3 : mesh N ^ n = mesh N ^ (d + 1) := congrArg _ F.dim
  have h4 : ∑ g' ∈ goodFibre B k m N (slice l₀ m g), gapTerm a σ B.radius m N g' =
      Real.exp (-(g * B.slack l₀)) * ∑ g' ∈ goodFibre B k m N (slice l₀ m g),
        F.value B m N (place σ k (m ^ 2) (slice l₀ m g)) 0 g
          fun i => g' (e i) - origin B m N (e i) := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun g' hg' => ?_
    rw [gapTerm_eq_configValue (J := J) ha hL hk e hg', sum_slack_slice hw,
      configShift_slice hw₀ hw, ← add_zero ((g : ℝ) • cutDirection a σ k l₀)]
    rfl
  rw [← h1, h3, h4]
  ring

end NormalFrame

/-- Sums over a box with one half-line. -/
theorem sum_boxPoints_cons {M : Type*} [AddCommMonoid M] {d : ℕ} {x : ℝ} (hx : 0 < x)
    (r : Fin (d + 1) → ℝ) (hr : r 0 = 0) {L : ℝ} (hL : 0 ≤ L) (f : (Fin (d + 1) → ℤ) → M) :
    ∑ h ∈ boxPoints x r L {0}, f h = ∑ j ∈ range (⌊L / x⌋₊ + 1),
      ∑ h ∈ boxPoints x (fun i => r i.succ) L ∅, f (Fin.cons (j : ℤ) h) := by
  classical
  have hzero (j : ℕ) : |x * (((j : ℤ) : ℝ) + r 0)| ≤ L ↔ j < ⌊L / x⌋₊ + 1 := by
    rw [hr, add_zero, Int.cast_natCast, abs_of_nonneg (by positivity), Nat.lt_succ_iff,
      Nat.le_floor_iff (by positivity), le_div_iff₀' hx]
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => Fin.cons (p.1 : ℤ) p.2) (fun h _ => ((h 0).toNat, Fin.tail h))
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have h3 : |x * (((Fin.cons (p.1 : ℤ) p.2 : Fin (d + 1) → ℤ) 0 : ℝ) + r 0)| ≤ L :=
      (hzero _).mpr (mem_range.mp h1)
    have h4 (i : Fin d) :
        |x * (((Fin.cons (p.1 : ℤ) p.2 : Fin (d + 1) → ℤ) i.succ : ℝ) + r i.succ)| ≤ L :=
      ((mem_boxPoints hx _ _ _ _).mp h2).1 i
    have h5 : ∀ i ∈ ({0} : Finset (Fin (d + 1))),
        0 ≤ (Fin.cons (p.1 : ℤ) p.2 : Fin (d + 1) → ℤ) i := by
      intro i hi
      obtain rfl := mem_singleton.mp hi
      exact Int.natCast_nonneg p.1
    exact (mem_boxPoints hx _ _ _ _).mpr ⟨Fin.cases h3 h4, h5⟩
  · intro h hh
    obtain ⟨h1, h2⟩ := (mem_boxPoints hx _ _ _ _).mp hh
    have h3 : ((h 0).toNat : ℤ) = h 0 := Int.toNat_of_nonneg (h2 0 (mem_singleton_self 0))
    refine mem_product.mpr ⟨mem_range.mpr ((hzero _).mp ?_), (mem_boxPoints hx _ _ _ _).mpr
      ⟨fun i => h1 i.succ, fun i hi => absurd hi (notMem_empty i)⟩⟩
    rw [h3]
    exact h1 0
  · intro p _
    simp
  · intro h hh
    have h3 : ((h 0).toNat : ℤ) = h 0 :=
      Int.toNat_of_nonneg (((mem_boxPoints hx _ _ _ _).mp hh).2 0 (mem_singleton_self 0))
    simp only [h3]
    exact Fin.cons_self_tail h

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

omit [FiniteDimensional ℝ V] in
/-- An enumeration of all gaps other than the cut gap which starts with the exceptional gap. -/
theorem exists_enumeration (hkl : k ≠ l₀) (m : ℕ) :
    ∃ e : Fin (d + 1) ≃ freeGaps k m (slice l₀ m (m ^ 2 + 1)),
      (e 0 : Fin (n + 1)) = l₀ ∧ ∀ i : Fin d, (e i.succ : Fin (n + 1)) = F.gap i := by
  classical
  have hmem (l) : l ∈ freeGaps k m (slice l₀ m (m ^ 2 + 1)) ↔ l ≠ k := by
    rw [freeGaps_slice_long]
    simp
  let f : Fin (d + 1) → freeGaps k m (slice l₀ m (m ^ 2 + 1)) :=
    Fin.cons ⟨l₀, (hmem _).mpr hkl.symm⟩ fun i => ⟨F.gap i, (hmem _).mpr (F.gap_ne i).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j
      refine Fin.cases (Fin.cases (fun _ => rfl) (fun j h => ?_) j)
        (fun i => Fin.cases (fun h => ?_) (fun j h => ?_) j) i
      · exact absurd (congrArg Subtype.val h).symm (F.gap_ne j).2
      · exact absurd (congrArg Subtype.val h) (F.gap_ne i).2
      · have h1 : (F.gap i : Fin (n + 1)) = F.gap j :=
          congrArg (fun x : freeGaps k m (slice l₀ m (m ^ 2 + 1)) => (x : Fin (n + 1))) h
        exact congrArg _ (F.gap.injective (Subtype.ext h1))
    · rintro ⟨l, hl⟩
      by_cases h : l = l₀
      · exact ⟨0, Subtype.ext h.symm⟩
      · have h1 : l ∈ fullGaps k l₀ := by simp [fullGaps, (hmem l).mp hl, h]
        refine ⟨(F.gap.symm ⟨l, h1⟩).succ, Subtype.ext ?_⟩
        change ((F.gap (F.gap.symm ⟨l, h1⟩) : fullGaps k l₀) : Fin (n + 1)) = l
        rw [Equiv.apply_symm_apply]
  exact ⟨Equiv.ofBijective f hf, rfl, fun i => rfl⟩

/-- **The slice with a long exceptional gap.** -/
theorem long_slice_sum_eq (ha : ∑ i, a i = 0) (hkl : k ≠ l₀)
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (hk : 0 < B.weight k)
    (hw₀ : B.weight l₀ = 0) (hw : ∀ l ≠ l₀, 0 < B.weight l) {J m N : ℕ} (hN : InBlock J m N)
    (hL : IsLarge B m N) (hs : B.slack l₀ = 0) :
    mesh N ^ n * ∑ g' ∈ goodFibre B k m N (slice l₀ m (m ^ 2 + 1)), gapTerm a σ B.radius m N g' =
      ∑ j ∈ range (⌊m / mesh N⌋₊ + 1), mesh N ^ (d + 1) * ∑ h ∈ F.box B m N,
        F.value B m N (place σ k (m ^ 2) (slice l₀ m (m ^ 2 + 1))) 0
          ((m ^ 2 + 1 + j : ℕ) : ℝ) h := by
  classical
  obtain ⟨e, he0, he⟩ := F.exists_enumeration hkl m
  let S := place σ k (m ^ 2) (slice l₀ m (m ^ 2 + 1))
  let f : (Fin (d + 1) → ℤ) → ℝ := fun h =>
    F.value B m N S 0 (m ^ 2 + 1 + h 0) (Fin.tail h)
  have h1 := sum_goodFibre hN hL hk ((isConfig_slice_long hkl hw m).mpr hs) e f
  have hH : (univ.filter fun i => B.weight (e i : Fin (n + 1)) = 0) = {0} := by
    ext i
    rw [mem_filter, mem_singleton]
    refine ⟨fun h => ?_, fun h => ⟨mem_univ _, by rw [h, he0, hw₀]⟩⟩
    by_contra hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
    rw [he] at h
    exact (hw _ (F.gap_ne i).2).ne' h.2
  have h2 : (freeBox B (fun i => (e i : Fin (n + 1))) J m).points N =
      boxPoints (mesh N) (fun i => originShift B N (e i)) m {0} := by
    change boxPoints _ _ _ (univ.filter fun i => B.weight (e i : Fin (n + 1)) = 0) = _
    rw [hH]
  have hr : originShift B N (e 0) = 0 := by simp [originShift, he0, hw₀]
  rw [h2, sum_boxPoints_cons (mesh_pos hL.pos) _ hr (Nat.cast_nonneg m)] at h1
  have h3 : mesh N ^ n = mesh N ^ (d + 1) := congrArg _ F.dim
  have h4 : ∑ g' ∈ goodFibre B k m N (slice l₀ m (m ^ 2 + 1)), gapTerm a σ B.radius m N g' =
      ∑ g' ∈ goodFibre B k m N (slice l₀ m (m ^ 2 + 1)),
        f fun i => g' (e i) - origin B m N (e i) := by
    refine sum_congr rfl fun g' hg' => ?_
    rw [gapTerm_eq_configValue (J := J) ha hL hk e hg', sum_slack_slice hw, hs, mul_zero,
      neg_zero, Real.exp_zero, one_mul, configShift_slice hw₀ hw]
    have h5 : ∑ i : Fin d, (mesh N * (((g' (e i.succ) - origin B m N (e i.succ) : ℤ) : ℝ) +
        originShift B N (e i.succ))) • cutDirection a σ k (e i.succ) =
          ∑ i : Fin d, (mesh N * (((g' (e i.succ) - origin B m N (e i.succ) : ℤ) : ℝ) +
            originShift B N (F.gap i))) • F.dir i := sum_congr rfl fun i _ => by
      rw [he i]
      rfl
    have h6 : ∑ i : Fin (d + 1), (mesh N * (((g' (e i) - origin B m N (e i) : ℤ) : ℝ) +
        originShift B N (e i))) • cutDirection a σ k (e i) +
          mesh N • (((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k l₀) =
        ∑ i : Fin d, (mesh N * (((g' (e i.succ) - origin B m N (e i.succ) : ℤ) : ℝ) +
          originShift B N (F.gap i))) • F.dir i +
            mesh N • (((m : ℝ) ^ 2 + 1 + ((g' (e 0) - origin B m N (e 0) : ℤ) : ℝ)) •
              cutDirection a σ k l₀ + 0) := by
      rw [Fin.sum_univ_succ, hr, h5, he0]
      push_cast
      module
    exact congrArg (configValue (m ^ 2) a S (cutDrift B k) (shortLength n (m ^ 2)) N) h6
  rw [h4, h1, h3, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine sum_congr (by simp only [box, he]) fun h _ => ?_
  simp only [f, Fin.cons_zero, Fin.tail_cons]
  push_cast
  rfl

end NormalFrame

end HearingTetrahedra.InsertionGerm
