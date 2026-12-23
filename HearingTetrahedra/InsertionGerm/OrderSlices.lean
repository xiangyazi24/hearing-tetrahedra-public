import HearingTetrahedra.BridgeGerm.MomentExpansion
import HearingTetrahedra.InsertionGerm.LineReduction

/-!
# One order with a single vanishing weight

If all gaps but one have positive weight in the enclosing ball, the good gap vectors are indexed by
the exceptional gap, and the sum over the other gaps runs over complete lattices.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- **The good gap vectors carry the sum.**  The sum over one order is the sum over the good gap
vectors, grouped by their truncated gaps, up to every power of the mesh. -/
theorem exists_sum_goodFibre_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) (J : ℕ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N, InBlock J m N →
      |mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g -
        ∑ c ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (m ^ 2 + 2),
          mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g| ≤
        C * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C, hC, h2⟩ := exists_gapTerm_le ha
  obtain ⟨c, hc, h3⟩ := exists_not_good_le ha hb B k
  obtain ⟨C', hC', h4⟩ := exists_small_sum a J hC hc
  obtain ⟨m₂, h5⟩ := exists_isLarge B J
  refine ⟨C', max 2 m₂, hC', fun m hm N hN => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hL := h5 m ((le_max_right _ _).trans hm) N hN
  let T : Finset (Fin (n + 1) → ℕ) := Fintype.piFinset fun _ => range (m ^ 2 + 2)
  have hgood : ∑ c ∈ T, mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      mesh N ^ n * ∑ g ∈ (gapSet σ N).filter (IsGood B k m N), gapTerm a σ B.radius m N g := by
    rw [← mul_sum]
    congr 1
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := (gapSet σ N).filter (IsGood B k m N))
      (g := truncate (m ^ 2)) (t := T) (fun g _ => Fintype.mem_piFinset.mpr fun l =>
        mem_range.mpr (by rw [truncate]; omega)) fun g => gapTerm a σ B.radius m N g)
    refine sum_congr rfl fun c _ => sum_congr ?_ fun _ _ => rfl
    ext g
    simp [goodFibre, and_assoc]
  change |_ - ∑ c ∈ T, _| ≤ _
  rw [hgood, ← sum_filter_add_sum_filter_not (gapSet σ N) (IsGood B k m N), mul_add,
    add_sub_cancel_left]
  refine h4 σ B.radius m N _ hN (filter_subset _ _) fun g hg => ?_
  obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
  refine (h2 σ B k B.radius m N hL.pos g hg1).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [sub_self, mul_zero, zero_sub, Real.exp_le_exp, neg_le_neg_iff]
  exact h3 m N hm2 hL g hg2

/-- The configuration with a prescribed gap at `l₀` and long gaps elsewhere. -/
def slice (l₀ : Fin (n + 1)) (m g : ℕ) (l : Fin (n + 1)) : ℕ := if l = l₀ then g else m ^ 2 + 1

/-- The value at the exceptional gap. -/
@[simp] theorem slice_self (l₀ : Fin (n + 1)) (m g : ℕ) : slice l₀ m g l₀ = g := if_pos rfl

/-- The value at the other gaps. -/
theorem slice_of_ne {l₀ l : Fin (n + 1)} (h : l ≠ l₀) (m g : ℕ) :
    slice l₀ m g l = m ^ 2 + 1 := if_neg h

omit [FiniteDimensional ℝ V] in
/-- Good gap vectors belong to slices. -/
theorem goodFibre_eq_empty {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {k l₀ : Fin (n + 1)} (hk : 0 < B.weight k) (hw : ∀ l ≠ l₀, 0 < B.weight l) {m N : ℕ}
    (hL : IsLarge B m N) {c : Fin (n + 1) → ℕ} (hc : c ≠ slice l₀ m (c l₀)) :
    goodFibre B k m N c = ∅ := by
  classical
  by_contra h
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨h1, h2, h3⟩ : g ∈ gapSet σ N ∧ IsGood B k m N g ∧ truncate (m ^ 2) g = c := by
    simpa [goodFibre] using hg
  have h4 := h3 ▸ h2.isConfig hL hk h1
  refine hc (funext fun l => ?_)
  by_cases hl : l = l₀
  · rw [hl, slice_self]
  · rw [slice_of_ne hl]
    by_cases hlk : l = k
    · rw [hlk]
      exact h4.2.1
    · exact ((h4.2.2 l hlk).resolve_left fun h => (hw l hl).ne' h.1).2

omit [FiniteDimensional ℝ V] in
/-- The sum over all configurations is the sum over the slices. -/
theorem sum_goodFibre_eq_slices {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {k l₀ : Fin (n + 1)} (hk : 0 < B.weight k) (hw : ∀ l ≠ l₀, 0 < B.weight l) {m N : ℕ}
    (hL : IsLarge B m N) (f : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (n + 1) => range (m ^ 2 + 2)),
        mesh N ^ n * ∑ g ∈ goodFibre B k m N c, f g =
      ∑ g₀ ∈ range (m ^ 2 + 2), mesh N ^ n * ∑ g ∈ goodFibre B k m N (slice l₀ m g₀), f g := by
  classical
  have hinj : Function.Injective (slice (n := n) l₀ m) := fun g g' h => by
    simpa using congrFun h l₀
  refine Eq.trans (Eq.symm ?_) (Finset.sum_map (range (m ^ 2 + 2)) ⟨slice l₀ m, hinj⟩
    fun c => mesh N ^ n * ∑ g ∈ goodFibre B k m N c, f g)
  refine Finset.sum_subset (fun c hc => ?_) fun c hc hc' => ?_
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hc
    refine Fintype.mem_piFinset.mpr fun l => mem_range.mpr ?_
    have := mem_range.mp hg
    simp only [Function.Embedding.coeFn_mk, slice]
    split_ifs <;> omega
  · rw [goodFibre_eq_empty hk hw hL, sum_empty, mul_zero]
    intro h
    exact hc' (Finset.mem_map.mpr ⟨c l₀, Fintype.mem_piFinset.mp hc l₀, h.symm⟩)

/-- The gaps other than the cut gap and the exceptional gap. -/
def fullGaps (k l₀ : Fin (n + 1)) : Finset (Fin (n + 1)) := univ.filter fun l => l ≠ k ∧ l ≠ l₀

/-- The free gaps of a slice with a short exceptional gap. -/
theorem freeGaps_slice {k l₀ : Fin (n + 1)} {m g : ℕ} (hg : g ≤ m ^ 2) :
    freeGaps k m (slice l₀ m g) = fullGaps k l₀ := by
  ext l
  simp only [freeGaps, fullGaps, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ⟨fun h hl => ?_, fun h => slice_of_ne h m g⟩
  rw [hl, slice_self] at h
  omega

/-- The free gaps of the slice with a long exceptional gap. -/
theorem freeGaps_slice_long (k l₀ : Fin (n + 1)) (m : ℕ) :
    freeGaps k m (slice l₀ m (m ^ 2 + 1)) = univ.filter fun l => l ≠ k := by
  ext l
  simp only [freeGaps, mem_filter, mem_univ, true_and]
  refine and_iff_left ?_
  by_cases hl : l = l₀
  · rw [hl, slice_self]
  · exact slice_of_ne hl m _

omit [FiniteDimensional ℝ V] in
/-- The displacement of a slice. -/
theorem configShift_slice {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {k l₀ : Fin (n + 1)} (hw₀ : B.weight l₀ = 0) (hw : ∀ l ≠ l₀, 0 < B.weight l) (m g : ℕ) :
    configShift B k (slice l₀ m g) = (g : ℝ) • cutDirection a σ k l₀ := by
  rw [configShift, Finset.sum_eq_single l₀]
  · rw [if_pos hw₀, slice_self]
  · intro l _ hl
    rw [if_neg (hw l hl).ne']
  · exact fun h => absurd (mem_univ l₀) h

omit [FiniteDimensional ℝ V] in
/-- The cost of a slice. -/
theorem sum_slack_slice {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {l₀ : Fin (n + 1)} (hw : ∀ l ≠ l₀, 0 < B.weight l) (m g : ℕ) :
    ∑ l, (slice l₀ m g l : ℝ) * B.slack l = g * B.slack l₀ := by
  rw [Finset.sum_eq_single l₀]
  · rw [slice_self]
  · intro l _ hl
    rw [B.slack_eq_zero (hw l hl), mul_zero]
  · exact fun h => absurd (mem_univ l₀) h

omit [FiniteDimensional ℝ V] in
/-- A slice with a short exceptional gap is a configuration if it is admissible. -/
theorem isConfig_slice {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {k l₀ : Fin (n + 1)} (hkl : k ≠ l₀) (hw₀ : B.weight l₀ = 0) (hw : ∀ l ≠ l₀, 0 < B.weight l)
    {m g : ℕ} (hg : g ≤ m ^ 2) :
    IsConfig B k m (slice l₀ m g) ↔ Admissible σ (slice l₀ m g) := by
  refine ⟨fun h => h.1, fun h => ⟨h, slice_of_ne hkl m g, fun l _ => ?_⟩⟩
  by_cases hl : l = l₀
  · rw [hl, slice_self]
    exact Or.inl ⟨hw₀, hg⟩
  · exact Or.inr ⟨B.slack_eq_zero (hw l hl), slice_of_ne hl m g⟩

omit [FiniteDimensional ℝ V] in
/-- The slice with a long exceptional gap is a configuration if and only if the exceptional point
is on the sphere. -/
theorem isConfig_slice_long {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {k l₀ : Fin (n + 1)} (hkl : k ≠ l₀) (hw : ∀ l ≠ l₀, 0 < B.weight l) (m : ℕ) :
    IsConfig B k m (slice l₀ m (m ^ 2 + 1)) ↔ B.slack l₀ = 0 := by
  have hval (l : Fin (n + 1)) : slice l₀ m (m ^ 2 + 1) l = m ^ 2 + 1 := by
    by_cases hl : l = l₀
    · rw [hl, slice_self]
    · exact slice_of_ne hl m _
  constructor
  · intro h
    rcases h.2.2 l₀ hkl.symm with h1 | h1
    · have := hval l₀
      omega
    · exact h1.1
  · intro h
    refine ⟨⟨fun i j hij h1 => ?_, fun j => ⟨Fin.last n, ?_, ?_⟩⟩, hval k, fun l _ => ?_⟩
    · have h2 := h1 j.castSucc (by simpa using hij) (by simp)
      rw [hval] at h2
      omega
    · simp
    · rw [hval]
      omega
    · by_cases hl : l = l₀
      · exact Or.inr ⟨hl ▸ h, hval l⟩
      · exact Or.inr ⟨B.slack_eq_zero (hw l hl), hval l⟩

end HearingTetrahedra.InsertionGerm
