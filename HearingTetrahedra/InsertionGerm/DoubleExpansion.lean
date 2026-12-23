import HearingTetrahedra.InsertionGerm.DoubleOrder
import HearingTetrahedra.InsertionGerm.SingleOrder

/-!
# The odd part of an order with two vanishing weights

The sums over regions and their reflections contain only even powers of the mesh.  So the odd part
of an order with two vanishing weights is half of the sum of the odd parts of two orders with a
single exceptional gap.  An exceptional gap runs over the full line only if its point lies on the
sphere.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

/-- Multiplication by a small constant and a power of the mesh. -/
theorem ParityApprox.scaled {δ J m : ℕ} {Λ : ℝ} {u : ℕ → ℝ} (h : ParityApprox δ J m Λ u)
    (hΛ : 0 ≤ Λ) {E : ℝ} (hE : |E| ≤ 1) (k : ℕ) (hk : Even (k + δ)) :
    ParityApprox 0 J m ((J + 2) ^ 2 * Λ) fun N => E * (mesh N ^ k * u N) := by
  refine ((((parityApprox_pow J m k).mul h).const_mul E).of_even (by simpa using hk)).mono ?_
  rw [one_mul]
  exact mul_le_of_le_one_left (by positivity) hE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin (3 + 1) → V} {σ : Equiv.Perm (Fin 3)}

open Classical in
/-- The even part for two short exceptional gaps. -/
def evenShort (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (k f p q : Fin (3 + 1)) (m N g h : ℕ) : ℝ :=
  if Admissible σ (double p q m g h) then Real.exp (-(g * B.slack p + h * B.slack q)) *
    (mesh N ^ 2 * (1 / 2 * gapPair B k 0 m N (double p q m g h) ![f] ∅)) else 0

open Classical in
/-- The even part for a short first and a long second exceptional gap. -/
def evenMixed (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (k f p q : Fin (3 + 1)) (m N g : ℕ) : ℝ :=
  if B.slack q = 0 ∧ Admissible σ (slice p m g) then Real.exp (-(g * B.slack p)) *
    (mesh N ^ 1 * (1 / 2 * gapPair B k 1 m N (double p q m g (m ^ 2 + 1)) ![q, f] {0})) else 0

open Classical in
/-- The even part for two long exceptional gaps. -/
def evenLong (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (k f p q : Fin (3 + 1)) (m N : ℕ) : ℝ :=
  if B.slack p = 0 ∧ B.slack q = 0 then
    1 / 2 * gapPair B k 0 m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) ![p, q, f] {0, 1} +
      -(1 / 4) * gapPair B k 0 m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) ![p, q, f] ∅ else 0

namespace DoubleGap

variable {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k} {k f p q : Fin (3 + 1)}
  (D : DoubleGap B k f p q)

include D

open Classical in
/-- The good gap vectors with a long second gap: half of the full line plus the even part. -/
theorem sum_mixed (ha : ∑ i, a i = 0) {J m N : ℕ} (hN : InBlock J m N) (hL : IsLarge B m N)
    {g : ℕ} (hg : g ≤ m ^ 2) :
    mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g (m ^ 2 + 1)),
      gapTerm a σ B.radius m N g' = (if B.slack q = 0 then
        1 / 2 * (if Admissible σ (slice p m g) then Real.exp (-(g * B.slack p)) *
          (mesh N * gapRegion B k m N (double p q m g (m ^ 2 + 1)) ![q, f] ∅) else 0) else 0) +
            evenMixed B k f p q m N g := by
  rw [evenMixed, slice_eq_double p q]
  by_cases hs : B.slack q = 0
  · by_cases hadm : Admissible σ (double p q m g (m ^ 2 + 1))
    · rw [D.sum_short_long ha hN hL hg hs hadm, gapRegion, regionSum_single (mesh_pos hL.pos),
        if_pos hs, if_pos hadm, if_pos ⟨hs, hadm⟩, gapRegion, gapPair]
      ring
    · rw [goodFibre_eq_empty_of_not_isConfig hL D.weight_cut fun h =>
        hadm (D.isConfig_iff.mp h).1, if_pos hs, if_neg hadm, if_neg fun h => hadm h.2]
      simp
  · rw [goodFibre_eq_empty_of_not_isConfig hL D.weight_cut fun h => ?_, if_neg hs,
      if_neg fun h => hs h.1]
    · simp
    · rcases (D.isConfig_iff.mp h).2.2 with h1 | h1
      · omega
      · exact hs h1.1

open Classical in
/-- The good gap vectors with a long second gap, summed over the first gap. -/
theorem sum_mixed_total (ha : ∑ i, a i = 0) {J m N : ℕ} (hN : InBlock J m N)
    (hL : IsLarge B m N) :
    ∑ g ∈ range (m ^ 2 + 1), mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g (m ^ 2 + 1)),
      gapTerm a σ B.radius m N g' = (if B.slack q = 0 then 1 / 2 else 0) *
        ∑ g ∈ range (m ^ 2 + 1), (if Admissible σ (slice p m g) then
          Real.exp (-(g * B.slack p)) *
            (mesh N * gapRegion B k m N (double p q m g (m ^ 2 + 1)) ![q, f] ∅) else 0) +
              ∑ g ∈ range (m ^ 2 + 1), evenMixed B k f p q m N g := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g hg => ?_
  rw [D.sum_mixed ha hN hL (Nat.lt_succ_iff.mp (mem_range.mp hg)), ite_mul, zero_mul]

/-- **The sum over the good gap vectors.** -/
theorem sum_double_eq (ha : ∑ i, a i = 0) (F : NormalFrame a σ k p 2)
    (hF : ∀ i, (F.gap i : Fin (3 + 1)) = ![q, f] i) (F' : NormalFrame a σ k q 2)
    (hF' : ∀ i, (F'.gap i : Fin (3 + 1)) = ![p, f] i) {J m N : ℕ} (hN : InBlock J m N)
    (hL : IsLarge B m N) :
    ∑ g ∈ range (m ^ 2 + 2), ∑ h ∈ range (m ^ 2 + 2),
        mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g h), gapTerm a σ B.radius m N g' =
      (if B.slack q = 0 then 1 / 2 else 0) *
          F.boxTotal B m N (((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k q) +
        (if B.slack p = 0 then 1 / 2 else 0) *
          F'.boxTotal B m N (((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k p) +
        (∑ g ∈ range (m ^ 2 + 1), ∑ h ∈ range (m ^ 2 + 1), evenShort B k f p q m N g h +
          ∑ g ∈ range (m ^ 2 + 1), evenMixed B k f p q m N g +
            ∑ h ∈ range (m ^ 2 + 1), evenMixed B k f q p m N h + evenLong B k f p q m N) := by
  classical
  have hx := mesh_pos hL.pos
  let φ : ℕ → ℕ → ℝ := fun g h =>
    mesh N ^ 3 * ∑ g' ∈ goodFibre B k m N (double p q m g h), gapTerm a σ B.radius m N g'
  have hle {g : ℕ} (hg : g ∈ range (m ^ 2 + 1)) : g ≤ m ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp hg)
  have hsplit : ∑ g ∈ range (m ^ 2 + 2), ∑ h ∈ range (m ^ 2 + 2), φ g h =
      ∑ g ∈ range (m ^ 2 + 1), ∑ h ∈ range (m ^ 2 + 1), φ g h +
        ∑ g ∈ range (m ^ 2 + 1), φ g (m ^ 2 + 1) + (∑ h ∈ range (m ^ 2 + 1), φ (m ^ 2 + 1) h +
          φ (m ^ 2 + 1) (m ^ 2 + 1)) := by
    rw [sum_range_succ, sum_range_succ _ (m ^ 2 + 1), ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun g _ => sum_range_succ _ _
  have hss : ∑ g ∈ range (m ^ 2 + 1), ∑ h ∈ range (m ^ 2 + 1), φ g h =
      ∑ g ∈ range (m ^ 2 + 1), ∑ h ∈ range (m ^ 2 + 1), evenShort B k f p q m N g h := by
    refine sum_congr rfl fun g hg => sum_congr rfl fun h hh => ?_
    simp only [φ, evenShort]
    split_ifs with hadm
    · rw [D.sum_short_short ha hN hL (hle hg) (hle hh) hadm, gapRegion, regionSum_empty hx]
      rfl
    · rw [goodFibre_eq_empty_of_not_isConfig hL D.weight_cut fun h =>
        hadm (D.isConfig_iff.mp h).1, sum_empty, mul_zero]
  have hsl := D.sum_mixed_total ha hN hL
  change ∑ g ∈ range (m ^ 2 + 1), φ g (m ^ 2 + 1) = _ at hsl
  have hls₀ : ∑ h ∈ range (m ^ 2 + 1), φ (m ^ 2 + 1) h = ∑ h ∈ range (m ^ 2 + 1), mesh N ^ 3 *
      ∑ g' ∈ goodFibre B k m N (double q p m h (m ^ 2 + 1)), gapTerm a σ B.radius m N g' :=
    sum_congr rfl fun h _ => by
      rw [D.double_symm]
  have hls := hls₀.trans (D.symm.sum_mixed_total ha hN hL)
  have hll : φ (m ^ 2 + 1) (m ^ 2 + 1) = (if B.slack p = 0 ∧ B.slack q = 0 then
      1 / 2 * gapRegion B k m N (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) ![p, q, f] {0} +
        1 / 2 * gapRegion B k m N (double q p m (m ^ 2 + 1) (m ^ 2 + 1)) ![q, p, f] {0} else 0) +
          evenLong B k f p q m N := by
    simp only [φ, evenLong]
    split_ifs with h
    · rw [D.sum_long_long ha hN hL h.1 h.2, ← D.gapRegion_exchange hL.pos]
      simp only [gapRegion, gapPair]
      rw [regionSum_pair hx, regionSum_empty hx]
      ring
    · rw [goodFibre_eq_empty_of_not_isConfig hL D.weight_cut fun h1 => ?_]
      · simp
      · obtain ⟨-, h2, h3⟩ := D.isConfig_iff.mp h1
        exact h ⟨(h2.resolve_left (by omega)).1, (h3.resolve_left (by omega)).1⟩
  change ∑ g ∈ range (m ^ 2 + 2), ∑ h ∈ range (m ^ 2 + 2), φ g h = _
  rw [hsplit, hss, hsl, hls, hll, D.boxTotal_eq F hF hL.pos, D.symm.boxTotal_eq F' hF' hL.pos]
  by_cases hp : B.slack p = 0 <;> by_cases hq : B.slack q = 0 <;>
    simp only [hp, hq, and_self, and_true, and_false, if_true, if_false] <;> ring

/-- **The even parts contain only even powers.** -/
theorem exists_parityApprox_even (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) (J : ℕ) :
    ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, ParityApprox 0 J m (Λ m) fun N =>
      ∑ g ∈ range (m ^ 2 + 1), ∑ h ∈ range (m ^ 2 + 1), evenShort B k f p q m N g h +
        ∑ g ∈ range (m ^ 2 + 1), evenMixed B k f p q m N g +
          ∑ h ∈ range (m ^ 2 + 1), evenMixed B k f q p m N h + evenLong B k f p q m N := by
  classical
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := D.ne
  have hinj {r s : Fin (3 + 1)} (h : r ≠ s) : Function.Injective ![r, s] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  have hinj3 : Function.Injective ![p, q, f] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [k4, k4.symm, k5, k5.symm, k6, k6.symm]
  obtain ⟨Λ₁, m₁, hΛ₁, h1⟩ := exists_parityApprox_gapValue ha hb B k ![f]
    (Function.injective_of_subsingleton _) (by simp [k1.symm]) (H := ∅)
      (by simp) J
  obtain ⟨Λ₂, m₂, hΛ₂, h2⟩ := exists_parityApprox_gapValue ha hb B k ![q, f] (hinj k5.symm)
    (by simp [Fin.forall_fin_succ, k1.symm, k3.symm]) (H := {0}) (by simp [D.weight_right]) J
  obtain ⟨Λ₃, m₃, hΛ₃, h3⟩ := exists_parityApprox_gapValue ha hb B k ![p, f] (hinj k4.symm)
    (by simp [Fin.forall_fin_succ, k1.symm, k2.symm]) (H := {0}) (by simp [D.weight_left]) J
  obtain ⟨Λ₄, m₄, hΛ₄, h4⟩ := exists_parityApprox_gapValue ha hb B k ![p, q, f] hinj3
    (by simp [Fin.forall_fin_succ, k1.symm, k2.symm, k3.symm]) (H := {0, 1})
      (by simp [D.weight_left, D.weight_right]) J
  obtain ⟨Λ₅, m₅, hΛ₅, h5⟩ := exists_parityApprox_gapValue ha hb B k ![p, q, f] hinj3
    (by simp [Fin.forall_fin_succ, k1.symm, k2.symm, k3.symm]) (H := ∅) (by simp) J
  have hsq : Moderate fun m => (m : ℝ) ^ 2 + 1 := (moderate_id.pow 2).add (moderate_const 1)
  let K : (ℕ → ℝ) → ℕ → ℝ := fun Λ m => (J + 2) ^ 2 * (|1 / 2| * Λ m)
  have hK {Λ : ℕ → ℝ} (h : Moderate Λ) : Moderate (K Λ) :=
    (moderate_const _).mul ((moderate_const _).mul h)
  refine ⟨fun m => ((m : ℝ) ^ 2 + 1) * (((m : ℝ) ^ 2 + 1) * K Λ₁ m) +
    ((m : ℝ) ^ 2 + 1) * K Λ₂ m + ((m : ℝ) ^ 2 + 1) * K Λ₃ m +
      (|1 / 2| * Λ₄ m + |-(1 / 4)| * Λ₅ m), max (max m₁ m₂) (max m₃ (max m₄ m₅)),
    (((hsq.mul (hsq.mul (hK hΛ₁))).add (hsq.mul (hK hΛ₂))).add (hsq.mul (hK hΛ₃))).add
      (((moderate_const _).mul hΛ₄).add ((moderate_const _).mul hΛ₅)), fun m hm => ?_⟩
  have hm1 := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm2 := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm3 := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm4 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm5 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hle {g h : ℕ} (r s : Fin (3 + 1)) (hg : g ≤ m ^ 2 + 1) (hh : h ≤ m ^ 2 + 1)
      (l : Fin (3 + 1)) : double r s m g h l ≤ m ^ 2 + 1 := by
    rw [double]
    split_ifs <;> omega
  have hexp {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hsum {K' : ℝ} {u : ℕ → ℕ → ℝ}
      (h : ∀ g ∈ range (m ^ 2 + 1), ParityApprox 0 J m K' (u g)) :
      ParityApprox 0 J m (((m : ℝ) ^ 2 + 1) * K') fun N =>
        ∑ g ∈ range (m ^ 2 + 1), u g N := by
    refine (parityApprox_sum _ h).mono (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    rfl
  have hpos {Λ : ℝ} {δ : ℕ} {u : ℕ → ℝ} (h : ParityApprox δ J m Λ u) : 0 ≤ Λ :=
    h.blockApprox.nonneg
  have hmem {g : ℕ} (hg : g ∈ range (m ^ 2 + 1)) : g ≤ m ^ 2 + 1 := (mem_range.mp hg).le
  refine (((hsum fun g hg => hsum fun h hh => ?_).add (hsum fun g hg => ?_)).add
    (hsum fun h hh => ?_)).add ?_
  · have h6 := (h1 m hm1 (double p q m g h) 0 (hle p q (hmem hg) (hmem hh))).const_mul (1 / 2)
    by_cases hadm : Admissible σ (double p q m g h)
    · simp only [evenShort, if_pos hadm]
      exact h6.scaled (hpos h6) (hexp (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg _)))) 2 (by decide)
    · simp only [evenShort, if_neg hadm]
      exact parityApprox_zero _ _ _ (mul_nonneg (by positivity) (hpos h6))
  · have h6 := (h2 m hm2 (double p q m g (m ^ 2 + 1)) 1 (hle p q (hmem hg) le_rfl)).const_mul
      (1 / 2)
    by_cases hadm : B.slack q = 0 ∧ Admissible σ (slice p m g)
    · simp only [evenMixed, if_pos hadm]
      exact h6.scaled (hpos h6) (hexp (mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg _))) 1
        (by decide)
    · simp only [evenMixed, if_neg hadm]
      exact parityApprox_zero _ _ _ (mul_nonneg (by positivity) (hpos h6))
  · have h6 := (h3 m hm3 (double q p m h (m ^ 2 + 1)) 1 (hle q p (hmem hh) le_rfl)).const_mul
      (1 / 2)
    by_cases hadm : B.slack p = 0 ∧ Admissible σ (slice q m h)
    · simp only [evenMixed, if_pos hadm]
      exact h6.scaled (hpos h6) (hexp (mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg _))) 1
        (by decide)
    · simp only [evenMixed, if_neg hadm]
      exact parityApprox_zero _ _ _ (mul_nonneg (by positivity) (hpos h6))
  · have h6 := (h4 m hm4 (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) 0
      (hle p q le_rfl le_rfl)).const_mul (1 / 2)
    have h7 := (h5 m hm5 (double p q m (m ^ 2 + 1) (m ^ 2 + 1)) 0
      (hle p q le_rfl le_rfl)).const_mul (-(1 / 4))
    by_cases hs : B.slack p = 0 ∧ B.slack q = 0
    · exact (h6.add h7).congr fun N _ => by
        rw [evenLong, if_pos hs]
        rfl
    · exact (parityApprox_zero _ _ _ (add_nonneg (hpos h6) (hpos h7))).congr fun N _ => by
        rw [evenLong, if_neg hs]

open Classical in
/-- **The odd part of an order with two vanishing weights.** -/
theorem exists_oddApprox (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) (hV : finrank ℝ V = 3)
    (F : NormalFrame a σ k p 2) (hF : ∀ i, (F.gap i : Fin (3 + 1)) = ![q, f] i)
    (F' : NormalFrame a σ k q 2) (hF' : ∀ i, (F'.gap i : Fin (3 + 1)) = ![p, f] i) (i : ℕ) :
    ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, OddApprox (2 * i + 1) m (Λ m)
      (fun j => (if B.slack q = 0 then 1 / 2 else 0) * F.meshCoeff B (i + 1) m j +
        (if B.slack p = 0 then 1 / 2 else 0) * F'.meshCoeff B (i + 1) m j) fun N =>
          mesh N ^ 3 * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g := by
  set J := 2 * i + 1 with hJ
  obtain ⟨C₀, m₀, hC₀, h0⟩ := exists_sum_goodFibre_error ha hb B k J
  obtain ⟨m₁, h1⟩ := exists_isLarge B J
  obtain ⟨Λ₂, m₂, hΛ₂, h2⟩ := D.exists_parityApprox_even ha hb J
  have hone (r : Fin (3 + 1)) {s : Fin (3 + 1)} (G : NormalFrame a σ k s 2)
      (hG : (G.gap 0 : Fin (3 + 1)) = r) (w : ℝ) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧
        ∀ m ≥ m₀, OddApprox J m (Λ m) (fun j => w * G.meshCoeff B (i + 1) m j) fun N =>
          w * G.boxTotal B m N (((m ^ 2 + 1 : ℕ) : ℝ) • cutDirection a σ k r) := by
    obtain ⟨C, m₃, hC, h3⟩ := G.exists_boxTotal_error ha hb hV B J ‖cutDirection a σ k r‖
    obtain ⟨Λ, m₄, hΛ, h4⟩ := exists_oddApprox_reduced G B i
    refine ⟨fun m => |w| * (Λ m + C), max m₁ (max m₃ m₄),
      (moderate_const _).mul (hΛ.add (moderate_const _)), fun m hm => ?_⟩
    refine ((h4 m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).of_close hC
      fun N hN => h3 m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) N
        hN _ ?_ ?_).const_mul w
    · rw [real_inner_smul_left, ← hG, G.inner_normal, mul_zero]
    · have hL := h1 m ((le_max_left _ _).trans hm) N hN
      have hx := mesh_nonneg N
      rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      push_cast
      exact hL.window_le
  obtain ⟨Λ₃, m₃, hΛ₃, h3⟩ := hone q F (hF 0) (if B.slack q = 0 then 1 / 2 else 0)
  obtain ⟨Λ₄, m₄, hΛ₄, h4⟩ := hone p F' (hF' 0) (if B.slack p = 0 then 1 / 2 else 0)
  refine ⟨fun m => Λ₃ m + Λ₄ m + Λ₂ m + C₀, max (max m₀ m₁) (max m₂ (max m₃ m₄)),
    ((hΛ₃.add hΛ₄).add hΛ₂).add (moderate_const _), fun m hm => ?_⟩
  have hm0 := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm1 := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm2 := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm4 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have h5 := ((h3 m hm3).add (h4 m hm4)).add (h2 m hm2).oddApprox
  simp only [add_zero] at h5
  refine h5.of_close hC₀ fun N hN => ?_
  have hL := h1 m hm1 N hN
  have h6 := h0 m hm0 N hN
  rw [D.sum_goodFibre_eq hL, D.sum_double_eq ha F hF F' hF' hN hL] at h6
  exact h6

end DoubleGap

end HearingTetrahedra.InsertionGerm
