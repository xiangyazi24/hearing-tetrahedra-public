import HearingTetrahedra.BridgeGerm.MomentExpansion
import HearingTetrahedra.FourContactZero.AnchoredMaximizers
import HearingTetrahedra.FourContactZero.OrthogonalWindows

/-!
# Lattice points near the maximizers with a fixed first place

The first label is at the first integer after a fixed multiple of the length.  The places of the other
labels near one maximizer form a box of a shifted lattice, and on this box the amplitude is the amplitude of
one short path.  All other places are exponentially small.
-/

noncomputable section

open Filter Finset
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The place of the first label. -/
def anchorPlace (α : ℝ) (N : ℕ) : ℕ := ⌈α * N⌉₊

/-- The rounding of the first place. -/
def anchorShift (α : ℝ) (N : ℕ) : ℝ := anchorPlace α N - α * N

/-- The rounding is between zero and one. -/
theorem anchorShift_mem {α : ℝ} (hα : 0 ≤ α) (N : ℕ) : 0 ≤ anchorShift α N ∧ anchorShift α N < 1 := by
  have h := Nat.ceil_lt_add_one (mul_nonneg hα N.cast_nonneg)
  have h' := Nat.le_ceil (α * N)
  rw [anchorShift, anchorPlace]
  exact ⟨by linarith, by linarith⟩

/-- The center of a box in the coordinate of one label. -/
def boxCenter (α : ℝ) (ρ : Fin n → ℝ) (N : ℕ) (j : Fin n) : ℝ := N * ρ j + anchorShift α N

/-- The lattice box around a maximizer. -/
def anchoredBox (α : ℝ) (ρ : Fin n → ℝ) (m : ℕ) : BoxData (∅ : Finset (Fin n)) 1 m where
  shift N j := ⌈boxCenter α ρ N j⌉ - boxCenter α ρ N j
  points N := boxPoints (mesh N) (fun j => ⌈boxCenter α ρ N j⌉ - boxCenter α ρ N j) m ∅
  shift_mem N _ := ⟨fun j => sub_nonneg.mpr (Int.le_ceil _), fun j => by
    have := (Int.ceil_lt_add_one (boxCenter α ρ N j)).le
    simp only [Pi.one_apply]
    linarith⟩
  shift_zero _ _ i hi := absurd hi (Finset.notMem_empty i)
  inOrthant _ _ _ _ i hi := absurd hi (Finset.notMem_empty i)
  le_box _ hN _ hg :=
    ((mem_boxPoints (mesh_pos ((pow_pos two_pos m).trans_le hN.1)) _ _ _ _).mp hg).1
  mem_points _ hN _ h1 h2 :=
    (mem_boxPoints (mesh_pos ((pow_pos two_pos m).trans_le hN.1)) _ _ _ _).mpr ⟨h2, h1⟩

/-- The point of a box in terms of the places. -/
theorem anchoredBox_point (α : ℝ) (ρ : Fin n → ℝ) (m N : ℕ) (u : Fin n → ℕ) (j : Fin n) :
    (anchoredBox α ρ m).point N (fun j => (u j : ℤ) - ⌈boxCenter α ρ N j⌉) j =
      mesh N * (u j - boxCenter α ρ N j) := by
  change mesh N * ((((u j : ℤ) - ⌈boxCenter α ρ N j⌉ : ℤ) : ℝ) +
    (⌈boxCenter α ρ N j⌉ - boxCenter α ρ N j)) = _
  push_cast
  ring

/-- A length is long compared with a window and a distance. -/
structure IsLong (n : ℕ) (ε : ℝ) (m N : ℕ) : Prop where
  /-- The length is positive. -/
  pos : 0 < N
  /-- The box is small. -/
  box_le : ((m : ℝ) + 1) * √N ≤ ε * N
  /-- The window is small. -/
  window_le : (m : ℝ) ^ 2 + 1 ≤ ε * N
  /-- The short path is shorter. -/
  short_lt : shortLength n (m ^ 2) < N
  /-- The window is at most a quarter. -/
  quarter_le : 4 * m ^ 2 ≤ N

/-- All lengths of a large dyadic range are long. -/
theorem exists_isLong (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ N, InBlock 1 m N → IsLong n ε m N := by
  have hmod : Moderate fun m => 4 * ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) :=
    (moderate_const _).mul ((moderate_id.pow 2).add (moderate_const 1))
  obtain ⟨m₀, h⟩ := hmod.eventually_mesh_le 1 (lt_min hε one_half_pos)
  refine ⟨m₀, fun m hm N hN => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 := h m hm N hN
  have hr0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN1
  have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN0)
  have hr2 : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN1.le
  rw [abs_of_nonneg (by positivity), mesh, ← div_eq_mul_inv, div_le_iff₀ hr0] at h1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : ((m : ℝ) ^ 2 + 1) ≤ ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h3 : min ε (1 / 2) * √(N : ℝ) ≤ ε * √N :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le
  have h4 : min ε (1 / 2) * √(N : ℝ) ≤ 1 / 2 * √N :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hr0.le
  have h5 : √(N : ℝ) ≤ N := by
    calc √(N : ℝ) ≤ √(N : ℝ) * √N := le_mul_of_one_le_right hr0.le hr1
      _ = N := hr2
  have h6 : ε * √(N : ℝ) ≤ ε * N := mul_le_mul_of_nonneg_left h5 hε.le
  have h7 : (m : ℝ) + 1 ≤ 4 * ((m : ℝ) ^ 2 + 1) := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
  refine ⟨hN0, ?_, by nlinarith [sq_nonneg (m : ℝ)], ?_, ?_⟩
  · calc ((m : ℝ) + 1) * √N ≤ ε * √N * √N := mul_le_mul_of_nonneg_right (by linarith) hr0.le
      _ = ε * N := by rw [mul_assoc, hr2]
  · have h8 : ((shortLength n (m ^ 2) : ℕ) : ℝ) < N := by
      rw [shortLength]
      push_cast
      nlinarith
    exact_mod_cast h8
  · have h8 : ((4 * m ^ 2 : ℕ) : ℝ) ≤ N := by
      push_cast
      nlinarith
    exact_mod_cast h8

/-- The reference places in the short path: labels in the order of the maximizer, at full distances. -/
def referencePlace (α : ℝ) (ρ : Fin n → ℝ) (K : ℕ) (i : Fin (n + 1)) : ℕ :=
  K + (K + 1) * #(univ.filter fun l =>
    (Fin.cons α ρ : Fin (n + 1) → ℝ) l < (Fin.cons α ρ : Fin (n + 1) → ℝ) i)

/-- The reference places lie in the short path. -/
theorem referencePlace_mem (α : ℝ) (ρ : Fin n → ℝ) (K : ℕ) (i : Fin (n + 1)) :
    K ≤ referencePlace α ρ K i ∧ referencePlace α ρ K i < shortLength n K := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have h1 : #(univ.filter fun l => (Fin.cons α ρ : Fin (n + 1) → ℝ) l <
      (Fin.cons α ρ : Fin (n + 1) → ℝ) i) ≤ n := by
    have h2 : (univ.filter fun l => (Fin.cons α ρ : Fin (n + 1) → ℝ) l <
        (Fin.cons α ρ : Fin (n + 1) → ℝ) i) ⊆ univ.erase i := fun l hl =>
      mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ (mem_filter.mp hl).2), mem_univ l⟩
    refine (card_le_card h2).trans (le_of_eq ?_)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have h2 := Nat.mul_le_mul_left (K + 1) h1
  rw [referencePlace, shortLength]
  linarith [Nat.mul_comm (K + 1) n, Nat.succ_mul n (K + 1)]

/-- Labels at different places of the maximizer have separated reference places. -/
theorem referencePlace_separated {α : ℝ} {ρ : Fin n → ℝ} (K : ℕ) {i j : Fin (n + 1)}
    (h : (Fin.cons α ρ : Fin (n + 1) → ℝ) i < (Fin.cons α ρ : Fin (n + 1) → ℝ) j) :
    referencePlace α ρ K i + K + 1 ≤ referencePlace α ρ K j := by
  have h1 : #(univ.filter fun l => (Fin.cons α ρ : Fin (n + 1) → ℝ) l <
      (Fin.cons α ρ : Fin (n + 1) → ℝ) i) < #(univ.filter fun l =>
        (Fin.cons α ρ : Fin (n + 1) → ℝ) l < (Fin.cons α ρ : Fin (n + 1) → ℝ) j) := by
    refine card_lt_card (ssubset_iff_of_subset (fun l hl => ?_) |>.mpr ⟨i, ?_, ?_⟩)
    · exact mem_filter.mpr ⟨mem_univ l, (mem_filter.mp hl).2.trans h⟩
    · exact mem_filter.mpr ⟨mem_univ i, h⟩
    · exact fun hi => lt_irrefl _ (mem_filter.mp hi).2
  have h2 := Nat.mul_le_mul_left (K + 1) h1
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  rw [referencePlace, referencePlace]
  omega

/-- The displacement of all labels, with the rounding of the first label removed. -/
theorem sum_displacement {a : Fin (n + 1) → V} (ha : ∑ i, a i = 0) (α : ℝ) (ρ : Fin n → ℝ) (N : ℕ)
    (u : Fin n → ℕ) :
    ∑ i, (((Fin.cons (anchorPlace α N) u : Fin (n + 1) → ℕ) i : ℝ) -
      N * (Fin.cons α ρ : Fin (n + 1) → ℝ) i) • a i =
        ∑ j, ((u j : ℝ) - boxCenter α ρ N j) • a j.succ := by
  rw [Fin.sum_univ_succ] at ha ⊢
  have h0 : a 0 = -∑ j : Fin n, a j.succ := eq_neg_of_add_eq_zero_left ha
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [h0, smul_neg, smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← neg_smul, ← add_smul, boxCenter, anchorShift]
  congr 1
  ring

variable [FiniteDimensional ℝ V] {a : Fin (n + 1) → V} {R α ε : ℝ} {F : Finset (Fin n → ℝ)}

/-- The rate near a maximizer. -/
theorem IsMaximizerSet.rate_eq (h : IsMaximizerSet a R α ε F) (ha : ∑ i, a i = 0) {ρ : Fin n → ℝ}
    (hρ : ρ ∈ F) {N : ℕ} (hN : 0 < N) {u : Fin n → ℕ}
    (hT : ∀ i, (Fin.cons (anchorPlace α N) u : Fin (n + 1) → ℕ) i ≤ N)
    (hu : ∀ i, |((Fin.cons (anchorPlace α N) u : Fin (n + 1) → ℕ) i : ℝ) -
      N * (Fin.cons α ρ : Fin (n + 1) → ℝ) i| ≤ ε * N) :
    rate N a (Fin.cons (anchorPlace α N) u) =
      N * R ^ 2 - ‖∑ j, ((u j : ℝ) - boxCenter α ρ N j) • a j.succ‖ ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let T : Fin (n + 1) → ℕ := Fin.cons (anchorPlace α N) u
  let X : Fin (n + 1) → ℝ := fun i => (T i : ℝ) - N * (Fin.cons α ρ : Fin (n + 1) → ℝ) i
  have h1 := h.quadratic ρ hρ (fun i => X i / N) fun i => by
    rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    exact hu i
  have h2 : (fun i => (Fin.cons α ρ : Fin (n + 1) → ℝ) i + X i / N) = fun i => (T i : ℝ) / N := by
    funext i
    simp only [X]
    field_simp
    ring
  have h3 : ∑ i, (X i / N) • a i =
      (N : ℝ)⁻¹ • ∑ j, ((u j : ℝ) - boxCenter α ρ N j) • a j.succ := by
    rw [← sum_displacement ha, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  rw [h2, h3, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hN0.le] at h1
  rw [rate_eq_circleRate hN ha hT, h1]
  field_simp

/-- **The terms near a maximizer.** -/
theorem IsMaximizerSet.term_eq (h : IsMaximizerSet a R α ε F) (ha : ∑ i, a i = 0) {ρ : Fin n → ℝ}
    (hρ : ρ ∈ F) {m N : ℕ} (hL : IsLong n ε m N) {u : Fin n → ℕ}
    (hu : ∀ i, |((Fin.cons (anchorPlace α N) u : Fin (n + 1) → ℕ) i : ℝ) -
      N * (Fin.cons α ρ : Fin (n + 1) → ℝ) i| ≤ ε * N) :
    Real.exp (-(N * R ^ 2)) * (cyclicTerm N (m ^ 2) a (Fin.cons (anchorPlace α N) u)).toReal =
      configValue (m ^ 2) a (referencePlace α ρ (m ^ 2))
        (-∑ i, (Fin.cons α ρ : Fin (n + 1) → ℝ) i • a i) (shortLength n (m ^ 2)) N
          (∑ j, (mesh N * ((u j : ℝ) - boxCenter α ρ N j)) • -a j.succ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hL.pos
  have hε := h.pos
  have hw := hL.window_le
  let T : Fin (n + 1) → ℕ := Fin.cons (anchorPlace α N) u
  let ρ' : Fin (n + 1) → ℝ := Fin.cons α ρ
  have hin (i) : 2 * ε ≤ ρ' i ∧ ρ' i ≤ 1 - 2 * ε :=
    Fin.cases h.anchor (fun j => by simpa [ρ'] using h.inside ρ hρ j) i
  have hb (i) : N * ρ' i - ε * N ≤ T i ∧ (T i : ℝ) ≤ N * ρ' i + ε * N := by
    have h1 := abs_le.mp (hu i)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hεN : 0 < ε * N := mul_pos hε hN0
  have hT (i) : m ^ 2 ≤ T i ∧ T i < N := by
    have h1 := hb i
    have h2 := mul_le_mul_of_nonneg_left (hin i).1 hN0.le
    have h3 := mul_le_mul_of_nonneg_left (hin i).2 hN0.le
    have h4 : ((m ^ 2 : ℕ) : ℝ) ≤ T i := by
      push_cast
      linarith
    have h5 : (T i : ℝ) < N := by linarith
    exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
  have hsep {i j} (hij : ρ' i < ρ' j) : T i + m ^ 2 + 1 ≤ T j := by
    have h1 := mul_le_mul_of_nonneg_left (h.separated ρ hρ i j hij) hN0.le
    have h2 : ((T i + m ^ 2 + 1 : ℕ) : ℝ) ≤ T j := by
      push_cast
      have h3 := (hb i).2
      have h4 := (hb j).1
      change (N : ℝ) * (ρ' i + 4 * ε) ≤ N * ρ' j at h1
      linarith
    exact_mod_cast h2
  have hsame : SameCoupledWindows (m ^ 2) a T (referencePlace α ρ (m ^ 2)) := by
    intro i j
    rcases lt_trichotomy (ρ' i) (ρ' j) with hij | hij | hij
    · exact Or.inr (sameWindows_pair_of_separated
        (Or.inl ⟨hsep hij, referencePlace_separated _ hij⟩))
    · by_cases he : i = j
      · subst he
        refine Or.inr fun k l => Or.inl ?_
        fin_cases k <;> fin_cases l <;> simp
      · exact Or.inl (h.orthogonal ρ hρ i j he hij)
    · exact Or.inr (sameWindows_pair_of_separated
        (Or.inr ⟨hsep hij, referencePlace_separated _ hij⟩))
  let Y : V := ∑ j, ((u j : ℝ) - boxCenter α ρ N j) • a j.succ
  have hz : ∑ j, (mesh N * ((u j : ℝ) - boxCenter α ρ N j)) • -a j.succ = -(mesh N • Y) := by
    rw [smul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [mul_smul, smul_neg, smul_neg]
  have hdrift : -((N : ℝ)⁻¹ • ∑ j, (T j : ℝ) • a j) =
      -∑ i, ρ' i • a i + mesh N • -(mesh N • Y) := by
    have h1 : Y = ∑ j, (T j : ℝ) • a j - (N : ℝ) • ∑ i, ρ' i • a i := by
      refine (sum_displacement ha α ρ N u).symm.trans ?_
      rw [smul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
    rw [smul_neg, smul_smul, ← sq, mesh_sq, h1, smul_sub, smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
    abel
  have hP : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hamp := localAmplitude_eq_shortAmplitude a hL.short_lt hP hT
    (fun i => referencePlace_mem α ρ (m ^ 2) i) hsame hdrift
  rw [cyclicTerm_eq_localAmplitude a hT, hamp, h.rate_eq ha hρ hL.pos (fun i => (hT i).2.le) hu,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
    configValue, hz, norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg (mesh_nonneg N), mesh_sq]
  congr 2
  ring

/-- **Places away from all boxes have an exponentially small term.** -/
theorem IsMaximizerSet.exists_rate_le (h : IsMaximizerSet a R α ε F) (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) : ∃ c L : ℝ, 0 < c ∧ ∀ m N : ℕ,
      IsLong n ε m N → ∀ u : Fin n → ℕ, (∀ j, u j < N) → anchorPlace α N < N →
        (∀ ρ ∈ F, ∃ j, (m : ℝ) < |mesh N * ((u j : ℝ) - boxCenter α ρ N j)|) →
          rate N a (Fin.cons (anchorPlace α N) u) ≤ N * R ^ 2 + (L - c * (m : ℝ) ^ 2) := by
  obtain ⟨η, hη, hfar⟩ := h.far
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive hb
  obtain ⟨L, hL0, hlip⟩ := exists_circleRate_lipschitz a (0 : Fin (n + 1))
  refine ⟨min η κ, L, lt_min hη hκ, fun m N hL u hu hanchor hout => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hL.pos
  have hα0 : 0 ≤ α := by linarith [h.anchor.1, h.pos]
  have hα1 : α ≤ 1 := by linarith [h.anchor.2, h.pos]
  have hshift := anchorShift_mem hα0 N
  have hT (i) : (Fin.cons (anchorPlace α N) u : Fin (n + 1) → ℕ) i ≤ N :=
    Fin.cases hanchor.le (fun j => by simpa using (hu j).le) i
  have hu01 (j) : (u j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN0).mpr (by exact_mod_cast (hu j).le)⟩
  have hm0 := sq_nonneg (m : ℝ)
  by_cases hcase : ∀ ρ ∈ F, ∃ j, ε < |(u j : ℝ) / N - ρ j|
  · have h1 := hfar (fun j => (u j : ℝ) / N) hu01 hcase
    have h2 : (fun i => ((Fin.cons (anchorPlace α N) u : Fin (n + 1) → ℕ) i : ℝ) / N) =
        Fin.cons ((anchorPlace α N : ℝ) / N) fun j => (u j : ℝ) / N := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have h3 := hlip (Fin.cons ((anchorPlace α N : ℝ) / N) fun j => (u j : ℝ) / N)
      (Fin.cons α fun j => (u j : ℝ) / N)
      (fun i => Fin.cases ⟨by simp; positivity, by
        simpa using (div_le_one hN0).mpr (by exact_mod_cast hanchor.le)⟩ (fun j => by
          simpa using hu01 j) i)
      (fun i => Fin.cases ⟨by simpa using hα0, by simpa using hα1⟩ (fun j => by
        simpa using hu01 j) i)
      (fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp)
    simp only [Fin.cons_zero] at h3
    have h4 : |(anchorPlace α N : ℝ) / N - α| ≤ 1 / N := by
      have h5 : (anchorPlace α N : ℝ) / N - α = anchorShift α N / N := by
        rw [anchorShift]
        field_simp
      rw [h5, abs_of_nonneg (div_nonneg hshift.1 hN0.le)]
      exact div_le_div_of_nonneg_right hshift.2.le hN0.le
    have h5 := (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_left h4 hL0))
    rw [rate_eq_circleRate hL.pos ha hT, h2]
    have h6 : circleRate a (Fin.cons ((anchorPlace α N : ℝ) / N) fun j => (u j : ℝ) / N) ≤
        R ^ 2 - η + L * (1 / N) := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hN0.le
    have h8 : (N : ℝ) * (R ^ 2 - η + L * (1 / N)) = N * R ^ 2 - η * N + L := by
      field_simp
    have h9 : (m : ℝ) ^ 2 ≤ N := by
      have : ((4 * m ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hL.quarter_le
      push_cast at this
      linarith
    have h10 : min η κ * (m : ℝ) ^ 2 ≤ η * N := mul_le_mul (min_le_left _ _) h9 hm0 hη.le
    linarith
  · push Not at hcase
    obtain ⟨ρ, hρ, hnear⟩ := hcase
    obtain ⟨j, hj⟩ := hout ρ hρ
    have h1 := h.rate_eq ha hρ hL.pos hT fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        have h2 : (anchorPlace α N : ℝ) - N * α = anchorShift α N := by
          rw [anchorShift, mul_comm]
        rw [h2, abs_of_nonneg hshift.1]
        linarith [hL.window_le]
      · simp only [Fin.cons_succ]
        have h2 : (u j : ℝ) - N * ρ j = N * ((u j : ℝ) / N - ρ j) := by field_simp
        rw [h2, abs_mul, abs_of_pos hN0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hnear j) hN0.le
    rw [h1]
    have h2 := hcoer fun j => (u j : ℝ) - boxCenter α ρ N j
    have h3 := single_le_sum (f := fun j => ((u j : ℝ) - boxCenter α ρ N j) ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ j)
    have h4 := pow_lt_pow_left₀ hj m.cast_nonneg two_ne_zero
    rw [sq_abs, mul_pow, mesh_sq, inv_mul_eq_div, lt_div_iff₀ hN0] at h4
    beta_reduce at h3
    have h5 : κ * (m : ℝ) ^ 2 ≤
        ‖∑ j, ((u j : ℝ) - boxCenter α ρ N j) • a j.succ‖ ^ 2 / N := by
      rw [le_div_iff₀ hN0, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h4.le.trans h3) hκ.le).trans h2
    have h6 : min η κ * (m : ℝ) ^ 2 ≤ κ * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
    linarith

end HearingTetrahedra.FourContactZero
