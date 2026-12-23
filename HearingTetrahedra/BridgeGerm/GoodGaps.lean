import HearingTetrahedra.BridgeGerm.NearOptimal

/-!
# Good gap vectors as lattice boxes

The good gap vectors with prescribed truncated gaps are the points of a box in a shifted lattice.  Gaps of
positive weight run over a full line, and long gaps of weight zero over a half-line behind the window.
-/

noncomputable section

open Finset
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

variable {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {k : Fin (n + 1)} {m N : ℕ}
  {g : Fin (n + 1) → ℕ}

/-- Prescribed truncated gaps for which there are good gap vectors. -/
def IsConfig (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) (m : ℕ)
    (c : Fin (n + 1) → ℕ) : Prop := Admissible σ c ∧ c k = m ^ 2 + 1 ∧
  ∀ l ≠ k, (B.weight l = 0 ∧ c l ≤ m ^ 2) ∨ (B.slack l = 0 ∧ c l = m ^ 2 + 1)

/-- Truncation does not change which gaps vanish. -/
theorem truncate_eq_zero (K : ℕ) (g : Fin (n + 1) → ℕ) (l : Fin (n + 1)) :
    truncate K g l = 0 ↔ g l = 0 := by
  rw [truncate]
  omega

/-- The truncated gaps of a good gap vector. -/
theorem IsGood.isConfig (hL : IsLarge B m N) (hk : 0 < B.weight k) (hg : IsGood B k m N g)
    (hmem : g ∈ gapSet σ N) : IsConfig B k m (truncate (m ^ 2) g) := by
  obtain ⟨hsum, hadm⟩ := mem_gapSet.mp hmem
  refine ⟨(admissible_congr (truncate_eq_zero _ _)).mpr hadm,
    min_eq_right (hg.window_lt hL hk hsum hk), fun l hl => ?_⟩
  rcases hg l hl with ⟨h1, h2⟩ | ⟨h1, -, h3⟩
  · exact Or.inl ⟨h1, (min_le_left _ _).trans h2⟩
  · refine Or.inr ⟨h1, min_eq_right ?_⟩
    by_cases hw : B.weight l = 0
    · rwa [behind, if_pos hw] at h3
    · exact hg.window_lt hL hk hsum (B.weight_pos hw)

/-- The gaps that are not prescribed. -/
def freeGaps (k : Fin (n + 1)) (m : ℕ)
    (c : Fin (n + 1) → ℕ) : Finset (Fin (n + 1)) :=
  univ.filter fun l => l ≠ k ∧ c l = m ^ 2 + 1

/-- The integer origin of a free gap. -/
def origin (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m N : ℕ)
    (l : Fin (n + 1)) : ℤ := ⌈(N * B.weight l : ℝ)⌉ + behind B m l

/-- The shift of the lattice of a free gap. -/
def originShift (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (N : ℕ)
    (l : Fin (n + 1)) : ℝ := ⌈(N * B.weight l : ℝ)⌉ - N * B.weight l

/-- Displacements relative to the integer origin. -/
theorem sub_origin (z : ℤ) (l : Fin (n + 1)) : ((z - origin B m N l : ℤ) : ℝ) + originShift B N l =
    z - N * B.weight l - behind B m l := by
  rw [origin, originShift]
  push_cast
  ring

/-- The scaled box of a lattice in a region is finite. -/
theorem finite_box {d : ℕ} {x : ℝ} (hx : 0 < x) (t : Fin d → ℝ) (r : ℝ) :
    {h : Fin d → ℤ | ∀ i, |x * (h i + t i)| ≤ r}.Finite := by
  refine (Set.Finite.pi' fun i => Set.finite_Icc ⌊-(r / x) - t i⌋ ⌈r / x - t i⌉).subset
    fun h hh i => ⟨?_, ?_⟩ <;> have h1 := hh i <;>
    rw [abs_mul, abs_of_pos hx, mul_comm, ← le_div_iff₀ hx, abs_le] at h1
  · exact_mod_cast (Int.floor_le _).trans (by linarith : -(r / x) - t i ≤ (h i : ℝ))
  · exact_mod_cast (by linarith : (h i : ℝ) ≤ r / x - t i).trans (Int.le_ceil _)

/-- The lattice points of a box in a region. -/
def boxPoints {d : ℕ} (x : ℝ) (t : Fin d → ℝ) (r : ℝ) (H : Finset (Fin d)) : Finset (Fin d → ℤ) := by
  classical
  exact if hx : 0 < x then (finite_box hx t r).toFinset.filter (InOrthant H) else ∅

/-- Membership in the set of lattice points of a box. -/
theorem mem_boxPoints {d : ℕ} {x : ℝ} (hx : 0 < x) (t : Fin d → ℝ) (r : ℝ) (H : Finset (Fin d))
    (h : Fin d → ℤ) : h ∈ boxPoints x t r H ↔ (∀ i, |x * (h i + t i)| ≤ r) ∧ InOrthant H h := by
  classical
  rw [boxPoints, dif_pos hx, mem_filter, Set.Finite.mem_toFinset]
  exact Iff.rfl

/-- The lattice box of the free gaps. -/
def freeBox (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {d : ℕ}
    (e : Fin d → Fin (n + 1)) (J m : ℕ) : BoxData (univ.filter fun i => B.weight (e i) = 0) J m where
  shift N i := originShift B N (e i)
  points N := boxPoints (mesh N) (fun i => originShift B N (e i)) m
    (univ.filter fun i => B.weight (e i) = 0)
  shift_mem N _ := ⟨fun i => sub_nonneg.mpr (Int.le_ceil _), fun i => by
    have := (Int.ceil_lt_add_one (N * B.weight (e i) : ℝ)).le
    simp only [originShift, Pi.one_apply]
    linarith⟩
  shift_zero N _ i hi := by
    rw [originShift, (mem_filter.mp hi).2]
    simp
  inOrthant _ hN _ hg :=
    ((mem_boxPoints (mesh_pos ((pow_pos two_pos m).trans_le hN.1)) _ _ _ _).mp hg).2
  le_box _ hN _ hg :=
    ((mem_boxPoints (mesh_pos ((pow_pos two_pos m).trans_le hN.1)) _ _ _ _).mp hg).1
  mem_points _ hN _ h1 h2 :=
    (mem_boxPoints (mesh_pos ((pow_pos two_pos m).trans_le hN.1)) _ _ _ _).mpr ⟨h2, h1⟩

/-- The good gap vectors with prescribed truncated gaps. -/
def goodFibre (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (m N : ℕ) (c : Fin (n + 1) → ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (gapSet σ N).filter fun g => IsGood B k m N g ∧ truncate (m ^ 2) g = c

/-- **The good gap vectors with prescribed truncated gaps are the points of a box.** -/
theorem sum_goodFibre {M : Type*} [AddCommMonoid M] {J : ℕ} (hN : InBlock J m N)
    (hL : IsLarge B m N) (hk : 0 < B.weight k) {c : Fin (n + 1) → ℕ} (hc : IsConfig B k m c)
    {d : ℕ} (e : Fin d ≃ freeGaps k m c) (f : (Fin d → ℤ) → M) :
    ∑ g ∈ goodFibre B k m N c, f (fun i => g (e i) - origin B m N (e i)) =
      ∑ h ∈ (freeBox B (fun i => (e i : Fin (n + 1))) J m).points N, f h := by
  classical
  have hmem (g) : g ∈ goodFibre B k m N c ↔
      g ∈ gapSet σ N ∧ IsGood B k m N g ∧ truncate (m ^ 2) g = c := by simp [goodFibre]
  have hfree (l) : l ∈ freeGaps k m c ↔ l ≠ k ∧ c l = m ^ 2 + 1 := by simp [freeGaps]
  refine sum_bij (fun g _ i => g (e i) - origin B m N (e i)) ?_ ?_ ?_ fun _ _ => rfl
  · intro g hg
    obtain ⟨h1, h2, h3⟩ := (hmem g).mp hg
    have hlong (i : Fin d) : m ^ 2 + 1 ≤ g (e i) := by
      have h4 := ((hfree _).mp (e i).2).2
      have h5 := congrFun h3 (e i)
      rw [truncate, h4] at h5
      omega
    have hgood (i : Fin d) := (h2 (e i) ((hfree _).mp (e i).2).1).resolve_left fun h => by
      have := hlong i
      omega
    refine (freeBox B _ J m).mem_points N hN _ (fun i hi => ?_) fun i => ?_
    · have h4 := hlong i
      rw [origin, behind, if_pos (mem_filter.mp hi).2, (mem_filter.mp hi).2]
      simp only [mul_zero, Int.ceil_zero]
      omega
    · have h4 := (hgood i).2.1
      change |mesh N * (((g (e i) - origin B m N (e i) : ℤ) : ℝ) + originShift B N (e i))| ≤ m
      rw [sub_origin]
      exact_mod_cast h4
  · intro g hg g' hg' h
    obtain ⟨h1, h2, h3⟩ := (hmem g).mp hg
    obtain ⟨h1', h2', h3'⟩ := (hmem g').mp hg'
    have hl (l) (hlk : l ≠ k) : g l = g' l := by
      by_cases hf : l ∈ freeGaps k m c
      · have h4 := congrFun h (e.symm ⟨l, hf⟩)
        simp only [Equiv.apply_symm_apply] at h4
        omega
      · have h4 := congrFun h3 l
        have h5 := congrFun h3' l
        rw [hfree] at hf
        have h6 := hc.2.2 l hlk
        simp only [truncate] at h4 h5
        omega
    funext l
    by_cases hlk : l = k
    · subst hlk
      have h4 := (mem_gapSet.mp h1).1.trans (mem_gapSet.mp h1').1.symm
      have h5 : ∑ i ∈ univ.erase l, g i = ∑ i ∈ univ.erase l, g' i :=
        sum_congr rfl fun i hi => hl i (ne_of_mem_erase hi)
      have h6 : g l + ∑ i ∈ univ.erase l, g i = ∑ i, g i := add_sum_erase _ _ (mem_univ l)
      have h7 : g' l + ∑ i ∈ univ.erase l, g' i = ∑ i, g' i := add_sum_erase _ _ (mem_univ l)
      omega
    · exact hl l hlk
  · intro h hh
    have hbox := (freeBox B (fun i => (e i : Fin (n + 1))) J m).le_box N hN h hh
    have horth := (freeBox B (fun i => (e i : Fin (n + 1))) J m).inOrthant N hN h hh
    have hN0 := hL.pos
    let y : Fin (n + 1) → ℕ := fun l => if hf : l ∈ freeGaps k m c then
      (h (e.symm ⟨l, hf⟩) + origin B m N l).toNat else c l
    have hyfree (i : Fin d) : y (e i) = (h i + origin B m N (e i)).toNat := by
      simp only [y, dif_pos (e i).2]
      rw [show (⟨(e i : Fin (n + 1)), (e i).2⟩ : freeGaps k m c) = e i from rfl,
        Equiv.symm_apply_apply]
    have habs (i : Fin d) :
        |mesh N * (((h i + origin B m N (e i) : ℤ) : ℝ) - N * B.weight (e i) -
          behind B m (e i))| ≤ m := by
      have h1 := hbox i
      rw [← sub_origin]
      change |mesh N * ((h i : ℝ) + originShift B N (e i))| ≤ m at h1
      rwa [add_sub_cancel_right]
    have hlong (i : Fin d) : (m ^ 2 + 1 : ℤ) ≤ h i + origin B m N (e i) := by
      by_cases hw : B.weight (e i) = 0
      · have h1 := horth i (mem_filter.mpr ⟨mem_univ i, hw⟩)
        rw [origin, behind, if_pos hw, hw]
        simp only [mul_zero, Int.ceil_zero]
        push_cast
        linarith
      · have h1 := (abs_le.mp (abs_le_of_mesh_mul_le hN0 (habs i))).1
        have h2 := hL.gap_ge (e i) (B.weight_pos hw)
        rw [behind, if_neg hw, Nat.cast_zero, sub_zero] at h1
        have h3 : 0 < n := by
          by_contra h
          have h4 : n = 0 := by omega
          subst h4
          exact ((hfree _).mp (e i).2).1 (Subsingleton.elim (α := Fin 1) _ _)
        have h4 : (1 : ℝ) ≤ n := by exact_mod_cast h3
        have hr0 := Real.sqrt_nonneg (N : ℝ)
        have h5 : (0 : ℝ) ≤ m * √N + (m ^ 2 + 1) := by positivity
        have h6 : ((m ^ 2 + 1 : ℤ) : ℝ) ≤ ((h i + origin B m N (e i) : ℤ) : ℝ) := by
          push_cast at h1 ⊢
          nlinarith
        exact_mod_cast h6
    have hycast (i : Fin d) : (y (e i) : ℤ) = h i + origin B m N (e i) := by
      rw [hyfree, Int.toNat_of_nonneg]
      exact le_trans (by positivity) (hlong i)
    have hynot (l) (hf : l ∉ freeGaps k m c) : y l = c l := by simp only [y, dif_neg hf]
    have hygood : IsGood B k m N y := by
      intro l hlk
      by_cases hf : l ∈ freeGaps k m c
      · obtain ⟨i, hi⟩ := e.surjective ⟨l, hf⟩
        have hil : (e i : Fin (n + 1)) = l := congrArg Subtype.val hi
        have h1 := hc.2.2 l hlk
        have h2 := ((hfree l).mp hf).2
        have h3 := habs i
        have h4 := hlong i
        rw [← hycast] at h3 h4
        rw [hil] at h3 h4
        refine Or.inr ⟨(h1.resolve_left fun h => by omega).1, by exact_mod_cast h3, ?_⟩
        rw [behind]
        split_ifs
        · exact_mod_cast h4
        · exact Nat.zero_le _
      · rw [hynot l hf]
        rw [hfree] at hf
        exact Or.inl ((hc.2.2 l hlk).resolve_right fun h => hf ⟨hlk, h.2⟩)
    have hsum : ∑ l ∈ univ.erase k, y l + (m ^ 2 + 1) ≤ N := by
      have h1 := hL.gap_ge k hk
      have h2 : ∑ l ∈ univ.erase k, ((y l : ℝ) - N * B.weight l) ≤
          n * (m * √N + (m ^ 2 + 1)) := by
        refine (sum_le_card_nsmul _ _ _ fun i hi =>
          (le_abs_self _).trans (hygood.abs_sub_le hN0 (ne_of_mem_erase hi))).trans (le_of_eq ?_)
        rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
          nsmul_eq_mul]
      have h3 := B.weight_sum
      rw [← add_sum_erase _ _ (mem_univ k)] at h3
      rw [sum_sub_distrib, ← mul_sum] at h2
      have h4 : (N : ℝ) * B.weight k + N * ∑ l ∈ univ.erase k, B.weight l = N := by
        rw [← mul_add, h3, mul_one]
      have hr0 : (0 : ℝ) ≤ m * √N := by positivity
      have h5 : ((∑ l ∈ univ.erase k, y l + (m ^ 2 + 1) : ℕ) : ℝ) ≤ N := by
        push_cast
        linarith
      exact_mod_cast h5
    let g : Fin (n + 1) → ℕ := Function.update y k (N - ∑ l ∈ univ.erase k, y l)
    have hgk : g k = N - ∑ l ∈ univ.erase k, y l := Function.update_self _ _ _
    have hgy (l) (hlk : l ≠ k) : g l = y l := Function.update_of_ne hlk _ _
    have hgsum : ∑ l, g l = N := by
      have h5 : ∑ i ∈ univ.erase k, g i = ∑ i ∈ univ.erase k, y i :=
        sum_congr rfl fun l hl => hgy l (ne_of_mem_erase hl)
      have h6 : g k + ∑ i ∈ univ.erase k, g i = ∑ i, g i := add_sum_erase _ _ (mem_univ k)
      omega
    have hggood : IsGood B k m N g := fun l hlk => by
      rw [hgy l hlk]
      exact hygood l hlk
    have htrunc : truncate (m ^ 2) g = c := by
      funext l
      rw [truncate]
      by_cases hlk : l = k
      · subst hlk
        rw [hgk, hc.2.1]
        omega
      · rw [hgy l hlk]
        by_cases hf : l ∈ freeGaps k m c
        · obtain ⟨i, hi⟩ := e.surjective ⟨l, hf⟩
          have hil : (e i : Fin (n + 1)) = l := congrArg Subtype.val hi
          have h4 := hlong i
          rw [← hycast, hil] at h4
          rw [((hfree l).mp hf).2]
          exact min_eq_right (by exact_mod_cast h4)
        · rw [hynot l hf]
          have h1 := hc.2.2 l hlk
          exact min_eq_left (by omega)
    have hadm : Admissible σ g :=
      (admissible_congr (truncate_eq_zero (m ^ 2) g)).mp (htrunc ▸ hc.1)
    refine ⟨g, (hmem g).mpr ⟨mem_gapSet.mpr ⟨hgsum, hadm⟩, hggood, htrunc⟩, funext fun i => ?_⟩
    rw [hgy _ ((hfree _).mp (e i).2).1, hycast, add_sub_cancel_right]

end HearingTetrahedra.BridgeGerm
