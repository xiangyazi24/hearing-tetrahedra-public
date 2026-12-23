import HearingTetrahedra.InsertionGerm.SliceSums
import HearingTetrahedra.LowContactFormula.OrderReduction

/-!
# Configurations with one long gap of weight zero

If a point of weight zero is on the sphere, its gap may be long.  The good gap vectors of such a
configuration are the points of a full lattice times a half-line.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm InsertionGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {d : ℕ}

/-- The configurations in which the gap `l₀` is long, as are the gaps of positive weight, and all
other gaps are short. -/
def longConfigs (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (l₀ : Fin (n + 1))
    (m : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun l => if B.weight l = 0 ∧ l ≠ l₀ then range (m ^ 2 + 1) else
    {m ^ 2 + 1}).filter (Admissible σ)

/-- Membership in the configurations with a long gap at `l₀`: the other gaps of weight zero are at
most `m ^ 2`, and all remaining gaps are equal to `m ^ 2 + 1`. -/
theorem mem_longConfigs {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {l₀ : Fin (n + 1)} {m : ℕ} {c : Fin (n + 1) → ℕ} : c ∈ longConfigs B l₀ m ↔ Admissible σ c ∧
      ∀ l, ((B.weight l = 0 ∧ l ≠ l₀) ∧ c l ≤ m ^ 2) ∨
        ((0 < B.weight l ∨ l = l₀) ∧ c l = m ^ 2 + 1) := by
  classical
  rw [longConfigs, mem_filter, Fintype.mem_piFinset, and_comm]
  refine and_congr_right fun _ => forall_congr' fun l => ?_
  by_cases h : B.weight l = 0 ∧ l ≠ l₀
  · rw [if_pos h, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => (h'.resolve_right fun h'' =>
      h''.1.elim (fun h1 => h1.ne' h.1) h.2).2⟩
  · rw [if_neg h, mem_singleton]
    refine ⟨fun h' => Or.inr ⟨?_, h'⟩, fun h' => (h'.resolve_left fun h'' => h h''.1).2⟩
    by_cases h1 : B.weight l = 0
    · exact Or.inr (not_not.mp fun h2 => h ⟨h1, h2⟩)
    · exact Or.inl (B.weight_pos h1)

/-- The gaps of the configurations with a long gap are truncated at `m ^ 2 + 1`. -/
theorem truncated_longConfigs (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (l₀ : Fin (n + 1)) : Truncated (longConfigs B l₀) := fun m c hc l => by
  rcases (mem_longConfigs.mp hc).2 l with h | h <;> omega

/-- If the long gap has positive weight, these are the configurations with short gaps of weight
zero. -/
theorem longConfigs_eq_configs {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k}
    {l₀ : Fin (n + 1)} (h : 0 < B.weight l₀) : longConfigs B l₀ = configs B := by
  ext m c
  rw [mem_longConfigs, mem_configs]
  refine and_congr_right fun _ => forall_congr' fun l => ?_
  have h1 : (B.weight l = 0 ∧ l ≠ l₀) ↔ B.weight l = 0 :=
    ⟨fun h' => h'.1, fun h' => ⟨h', fun h2 => h.ne' (h2 ▸ h')⟩⟩
  have h2 : (0 < B.weight l ∨ l = l₀) ↔ 0 < B.weight l :=
    ⟨fun h' => h'.elim id fun h3 => h3 ▸ h, Or.inl⟩
  rw [h1, h2]

variable {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {k l₀ : Fin (n + 1)} {m : ℕ}
  {c : Fin (n + 1) → ℕ}

/-- The configurations with a long gap satisfy the conditions of the configurations of the ball. -/
theorem isConfig_of_mem_longConfigs (hk : 0 < B.weight k) (hs : B.slack l₀ = 0)
    (hc : c ∈ longConfigs B l₀ m) : IsConfig B k m c := by
  obtain ⟨hadm, hval⟩ := mem_longConfigs.mp hc
  refine ⟨hadm, ((hval k).resolve_left fun h => hk.ne' h.1.1).2, fun l _ => (hval l).imp
    (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨h.1.elim B.slack_eq_zero fun h' => h' ▸ hs, h.2⟩⟩

/-- An enumeration of the long gaps which starts with the gap of weight zero. -/
theorem exists_long_enumeration (gap : Fin d ≃ {l : Fin (n + 1) // l ≠ k ∧ 0 < B.weight l})
    (hkl : l₀ ≠ k) (hw : B.weight l₀ = 0) (hc : c ∈ longConfigs B l₀ m) :
    ∃ E : Fin (d + 1) ≃ freeGaps k m c, (E 0 : Fin (n + 1)) = l₀ ∧
      ∀ i : Fin d, (E i.succ : Fin (n + 1)) = gap i := by
  classical
  obtain ⟨-, hval⟩ := mem_longConfigs.mp hc
  have hmem (l) : l ∈ freeGaps k m c ↔ l ≠ k ∧ (0 < B.weight l ∨ l = l₀) := by
    rw [freeGaps, mem_filter, and_iff_right (mem_univ _)]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact ((hval l).resolve_left fun h' => by omega).1
    · exact ((hval l).resolve_left fun h' => h.elim (fun h1 => h1.ne' h'.1.1) h'.1.2).2
  have hne (i : Fin d) : (gap i : Fin (n + 1)) ≠ l₀ := fun h => (gap i).2.2.ne' (h ▸ hw)
  let f : Fin (d + 1) → freeGaps k m c :=
    Fin.cons ⟨l₀, (hmem _).mpr ⟨hkl, Or.inr rfl⟩⟩ fun i =>
      ⟨gap i, (hmem _).mpr ⟨(gap i).2.1, Or.inl (gap i).2.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j
      refine Fin.cases (Fin.cases (fun _ => rfl) (fun j h => ?_) j)
        (fun i => Fin.cases (fun h => ?_) (fun j h => ?_) j) i
      · exact absurd (congrArg Subtype.val h).symm (hne j)
      · exact absurd (congrArg Subtype.val h) (hne i)
      · have h1 : (gap i : Fin (n + 1)) = gap j :=
          congrArg (fun x : freeGaps k m c => (x : Fin (n + 1))) h
        exact congrArg _ (gap.injective (Subtype.ext h1))
    · rintro ⟨l, hl⟩
      by_cases h : l = l₀
      · exact ⟨0, Subtype.ext h.symm⟩
      · have h1 : l ≠ k ∧ 0 < B.weight l :=
          ⟨((hmem l).mp hl).1, ((hmem l).mp hl).2.resolve_right h⟩
        refine ⟨(gap.symm ⟨l, h1⟩).succ, Subtype.ext ?_⟩
        change ((gap (gap.symm ⟨l, h1⟩) : {l // l ≠ k ∧ 0 < B.weight l}) : Fin (n + 1)) = l
        rw [Equiv.apply_symm_apply]
  exact ⟨Equiv.ofBijective f hf, rfl, fun i => rfl⟩

/-- The sum of the shifts of the origins. -/
def originSum (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (N : ℕ) (gap : Fin d → Fin (n + 1)) : V :=
  ∑ i, originShift B N (gap i) • cutDirection a σ k (gap i)

variable [FiniteDimensional ℝ V]

/-- **The good gap vectors of a configuration with a long gap of weight zero.** -/
theorem long_fibre_sum (ha : ∑ i, a i = 0) (hk : 0 < B.weight k) (hkl : l₀ ≠ k)
    (hw : B.weight l₀ = 0) (hs : B.slack l₀ = 0)
    (gap : Fin d ≃ {l : Fin (n + 1) // l ≠ k ∧ 0 < B.weight l}) (hdim : n = d + 2) {J N : ℕ}
    (hN : InBlock J m N) (hL : IsLarge B m N) (hc : c ∈ longConfigs B l₀ m) :
    mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      Real.exp (-∑ l, c l * B.slack l) * ∑ j ∈ range (⌊m / mesh N⌋₊ + 1), mesh N ^ 2 *
        (mesh N ^ d * ∑ h ∈ boxPoints (mesh N) (fun i => originShift B N (gap i)) m ∅,
          configValue (m ^ 2) a (configPlaces σ k m c) (cutDrift B k) (shortLength n (m ^ 2)) N
            (mesh N • (∑ i, (h i : ℝ) • cutDirection a σ k (gap i) +
              (originSum B k N (fun i => gap i) +
                (configShift B k c + (j : ℝ) • cutDirection a σ k l₀))))) := by
  classical
  obtain ⟨E, hE0, hE⟩ := exists_long_enumeration gap hkl hw hc
  let f : (Fin (d + 1) → ℤ) → ℝ := fun h =>
    configValue (m ^ 2) a (configPlaces σ k m c) (cutDrift B k) (shortLength n (m ^ 2)) N
      (mesh N • (∑ i : Fin d, (h i.succ : ℝ) • cutDirection a σ k (gap i) +
        (originSum B k N (fun i => gap i) +
          (configShift B k c + (h 0 : ℝ) • cutDirection a σ k l₀))))
  have h1 := sum_goodFibre hN hL hk (isConfig_of_mem_longConfigs hk hs hc) E f
  have hH : (univ.filter fun i => B.weight (E i : Fin (n + 1)) = 0) = {0} := by
    ext i
    rw [mem_filter, mem_singleton]
    refine ⟨fun h => ?_, fun h => ⟨mem_univ _, by rw [h, hE0, hw]⟩⟩
    by_contra hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
    rw [hE] at h
    exact (gap i).2.2.ne' h.2
  have h2 : (freeBox B (fun i => (E i : Fin (n + 1))) J m).points N =
      boxPoints (mesh N) (fun i => originShift B N (E i)) m {0} := by
    change boxPoints _ _ _ (univ.filter fun i => B.weight (E i : Fin (n + 1)) = 0) = _
    rw [hH]
  have hr : originShift B N (E 0) = 0 := by simp [originShift, hE0, hw]
  rw [h2, sum_boxPoints_cons (mesh_pos hL.pos) _ hr (Nat.cast_nonneg m)] at h1
  have h3 : ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      Real.exp (-∑ l, c l * B.slack l) * ∑ g ∈ goodFibre B k m N c,
        f fun i => g (E i) - origin B m N (E i) := by
    rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [gapTerm_eq_configValue (J := J) ha hL hk E hg]
    have h6 : ∑ i : Fin (d + 1), (mesh N * (((g (E i) - origin B m N (E i) : ℤ) : ℝ) +
        originShift B N (E i))) • cutDirection a σ k (E i) + mesh N • configShift B k c =
          mesh N • (∑ i : Fin d, ((g (E i.succ) - origin B m N (E i.succ) : ℤ) : ℝ) •
            cutDirection a σ k (gap i) + (originSum B k N (fun i => gap i) +
              (configShift B k c + ((g (E 0) - origin B m N (E 0) : ℤ) : ℝ) •
                cutDirection a σ k l₀))) := by
      rw [Fin.sum_univ_succ, hr, hE0, originSum]
      have h7 : ∑ i : Fin d, (mesh N * (((g (E i.succ) - origin B m N (E i.succ) : ℤ) : ℝ) +
          originShift B N (E i.succ))) • cutDirection a σ k (E i.succ) =
            mesh N • ∑ i : Fin d, ((g (E i.succ) - origin B m N (E i.succ) : ℤ) : ℝ) •
              cutDirection a σ k (gap i) +
                mesh N • ∑ i : Fin d, originShift B N (gap i) • cutDirection a σ k (gap i) := by
        rw [← smul_add, ← sum_add_distrib, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hE i, ← add_smul, smul_smul]
      rw [h7, add_zero, mul_smul]
      simp only [smul_add]
      abel
    exact congrArg (fun x => Real.exp (-∑ l, c l * B.slack l) * configValue (m ^ 2) a
      (configPlaces σ k m c) (cutDrift B k) (shortLength n (m ^ 2)) N x) h6
  have h4 : mesh N ^ n = mesh N ^ 2 * mesh N ^ d := by rw [← pow_add, add_comm 2, ← hdim]
  rw [h3, h1, h4, mul_left_comm, mul_sum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [mul_assoc]
  have h5 : boxPoints (mesh N) (fun i : Fin d => originShift B N (E i.succ)) m ∅ =
      boxPoints (mesh N) (fun i => originShift B N (gap i)) m ∅ := by simp only [hE]
  rw [h5]
  refine congrArg _ (congrArg _ (sum_congr rfl fun h _ => ?_))
  simp only [f, Fin.cons_zero, Fin.cons_succ, Int.cast_natCast]

omit [FiniteDimensional ℝ V] in
/-- A displacement along the long gaps is bounded below by each coordinate. -/
theorem gap_displacement_le {δ : ℝ} (hδ : ∀ (y : Fin (n + 1) → ℝ) (l : Fin (n + 1)), l ≠ k →
      δ * |y l| ≤ ‖∑ l, y l • cutDirection a σ k l‖)
    (gap : Fin d ≃ {l : Fin (n + 1) // l ≠ k ∧ 0 < B.weight l}) (hw : B.weight l₀ = 0)
    (t : Fin d → ℝ) (x : ℝ) (i : Fin d) :
    δ * |t i| ≤ ‖∑ i, t i • cutDirection a σ k (gap i) + x • cutDirection a σ k l₀‖ := by
  classical
  let y : Fin (n + 1) → ℝ := fun l => if hl : l ≠ k ∧ 0 < B.weight l then t (gap.symm ⟨l, hl⟩) else
      0
  have hy (i : Fin d) : y (gap i) = t i := by
    simp only [y, dif_pos (gap i).2]
    rw [show (⟨(gap i : Fin (n + 1)), (gap i).2⟩ : {l // l ≠ k ∧ 0 < B.weight l}) = gap i from rfl,
      Equiv.symm_apply_apply]
  have h1 : ∑ l, y l • cutDirection a σ k l = ∑ i, t i • cutDirection a σ k (gap i) := by
    simp only [← hy]
    rw [gap.sum_comp fun l : {l // l ≠ k ∧ 0 < B.weight l} => y l • cutDirection a σ k l]
    rw [← sum_subtype (univ.filter fun l => l ≠ k ∧ 0 < B.weight l) (by simp)
      fun l => y l • cutDirection a σ k l, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · simp only [y, dif_neg hl, zero_smul]
  have hne : (gap i : Fin (n + 1)) ≠ l₀ := fun h => (gap i).2.2.ne' (h ▸ hw)
  have h2 := hδ (fun l => y l + if l = l₀ then x else 0) (gap i) (gap i).2.1
  simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true, if_neg
      hne,
    add_zero, hy, h1] at h2
  exact h2

end HearingTetrahedra.LowContactFormula
