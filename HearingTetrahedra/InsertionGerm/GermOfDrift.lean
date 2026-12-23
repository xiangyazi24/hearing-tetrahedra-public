import HearingTetrahedra.InsertionGerm.CoefficientLimit
import HearingTetrahedra.InsertionGerm.SingleOrder

/-!
# The odd coefficients from the limit of the drift sums

If every order of maximal radius has a single vanishing weight, the odd coefficients of the
normalized moment are determined by the limit of the sums of exponentials in the drift: they are
the odd coefficients of the limit, multiplied by the universal factors of the heat kernel.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw NormalFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- **The normalized moment as a sum over orders.** -/
theorem exists_moment_sum_error (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (J : ℕ) : ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N,
      InBlock J m N → |normalizedMoment a R N -
        ∑ σ : Equiv.Perm (Fin n), mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g| ≤
          C * mesh N ^ (J + 1) := by
  classical
  borelize V
  obtain ⟨C, c, hC, hc, h2⟩ := exists_cyclic_error a ha0
  obtain ⟨D, hD, h3⟩ := exists_lintegral_prod_cell_le a
  obtain ⟨C₁, hC₁, h4⟩ := exists_tail_le J (n + 4) hc
  obtain ⟨m₁, h5⟩ := ((moderate_const 4).mul (moderate_id.pow 2)).eventually_mesh_le J one_pos
  refine ⟨C.toReal * C₁, max 1 m₁, by positivity, fun m hm N hN => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h4K : 4 * m ^ 2 ≤ N := by
    have h6 := h5 m ((le_max_right _ _).trans hm) N hN
    rw [abs_of_nonneg (by positivity)] at h6
    have h7 := le_of_mul_mesh_le hN0 h6
    exact_mod_cast h7
  have hfin (t : Fin (n + 1) → ℕ) (ht : ∀ i, t i < N) : cyclicTerm N (m ^ 2) a t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
      ((lintegral_mono fun ω => Finset.prod_le_prod' fun i _ => cyclicRecord_le _ _ _ _).trans
        (h3 N t ht))
  have h6 := h2 N (m ^ 2) (N * R ^ 2) (pow_pos hm1 2) h4K fun s hs => rate_le ha B hR hs
  have hE : C * N ^ (Fintype.card (Fin (n + 1)) + 3) *
      ENNReal.ofReal (Real.exp (N * R ^ 2 - c * (m ^ 2 : ℕ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      ENNReal.ofReal_ne_top
  have h7 := abs_toReal_sub_le (ENNReal.sum_ne_top.mpr fun t _ => hfin _ fun i => (t i).2) hE
    h6.1 h6.2
  rw [← cyclic_sum_eq ha R hN0 hfin, normalizedMoment, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN0)
  have hden : 1 ≤ (N : ℝ) * √N ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN0) (one_le_pow₀ hr1)
  rw [abs_of_pos (zero_lt_one.trans_le hden)]
  refine (div_le_self (by positivity) hden).trans
    ((mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Fintype.card_fin]
  have h8 : Real.exp (-(N * R ^ 2)) * (C.toReal * (N : ℝ) ^ (n + 1 + 3) *
      Real.exp (N * R ^ 2 - c * (m ^ 2 : ℕ))) =
        C.toReal * (Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ (n + 4)) := by
    rw [show -(c * (m : ℝ) ^ 2) = -(N * R ^ 2) + (N * R ^ 2 - c * (m ^ 2 : ℕ)) by push_cast; ring,
      Real.exp_add]
    ring
  rw [h8, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h4 m N hN) ENNReal.toReal_nonneg

/-- Gaussian decay in the index beats every geometric rate. -/
theorem exp_neg_sq_le_pow {κ : ℝ} (hκ : 0 < κ) (q m : ℕ) :
    Real.exp (-(κ * (m : ℝ) ^ 2)) ≤ Real.exp ((q : ℝ) ^ 2 / (4 * κ)) * (1 / 2) ^ (q * m) := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h2 : Real.exp (-1) ^ (q * m) ≤ (1 / 2) ^ (q * m) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have h3 : (q : ℝ) ^ 2 / (4 * κ) + (q : ℝ) * m * -1 + κ * m ^ 2 =
      (q - 2 * κ * m) ^ 2 / (4 * κ) := by
    field_simp
    ring
  have h4 : 0 ≤ (q - 2 * κ * m) ^ 2 / (4 * κ) := by positivity
  linarith

/-- The expansion of a function of the drift at zero. -/
def DriftExpansion (G : ℝ → ℝ) (Q : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ D ε : ℝ, 0 < ε ∧ ∀ l : ℝ, 0 < l → l ≤ ε →
    |G l - ∑ j ∈ range (J + 1), Q j * l ^ j| ≤ D * l ^ (J + 1)

/-- Convergence of functions of the drift with a Gaussian rate in the index, up to a power of the
drift. -/
def DriftLimit (H : ℕ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (C κ ε : ℝ), 0 < κ ∧ 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ ε →
    l ^ r * |l * H m l - G l| ≤ C * Real.exp (-(κ * (m : ℝ) ^ 2))

/-- **The odd coefficients from the limit of the drift sums.**  The odd part of the sum over all
orders is a combination of the odd parts of single orders.  An order whose exceptional point is
strictly inside the sphere may be taken at negative drift. -/
theorem odd_coefficient_eq (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) {ι : Type*} [Fintype ι] {τ : ι → Equiv.Perm (Fin n)}
    {B' : ∀ x, EnclosingBall fun k : Fin (n + 1) => orderPoint a (τ x) k}
    (S : ∀ x, SingleGap (B' x)) (w : ι → ℝ) {ε : ι → ℝ}
    (hε : ∀ x, IsSide (B' x) (S x).gap₀ (ε x))
    (hodd : ∀ i, ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox (2 * i + 1) m (Λ m) (fun j => ∑ x, w x * (S x).meshCoeff (i + 1) m j) fun N =>
        ∑ σ, mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g) {c : ℕ → ℝ}
    (hc : ∀ j, Tendsto (BridgeCoefficient.residual (fun k => normalizedMoment a R (k + 1)) c j)
      atTop (𝓝 (c j))) {G : ℝ → ℝ} {Q : ℕ → ℝ} (hG : DriftExpansion G Q)
    (hlim : DriftLimit (fun m l => ∑ x, w x * (S x).drift m (ε x * l)) G) (i : ℕ) :
    c (2 * i + 1) = heatFactor i * Q (2 * i + 1) := by
  classical
  set M := i + 1 with hM
  -- the coefficients converge
  let q : ℕ → ℕ → ℝ := fun m j => ∑ x : ι, w x * planeMass (S x).frame.dir *
    (signFactor (ε x) j * (S x).frame.orderCoeff (B' x) M m j)
  have hq : Tendsto (fun m => q m (2 * i + 1)) atTop (𝓝 (Q (2 * i + 1))) := by
    obtain ⟨r, C, κ, ε₁, hκ, hε₁, h1⟩ := hlim
    obtain ⟨D, ε₂, hε₂, h2⟩ := hG (2 * M)
    choose K hK h3 using fun x : ι => (S x).frame.exists_driftSum_side_expansion (B' x) (hε x) M
    let Λ : ℕ → ℝ := fun m =>
      ∑ x : ι, |w x * planeMass (S x).frame.dir| * (K x * growthBound n M m) +
      |C| * Real.exp (((2 * M + r + 1 : ℕ) : ℝ) ^ 2 / (4 * κ))
    have hΛ : Moderate Λ := (moderate_sum _ fun x _ => (moderate_const _).mul
      ((moderate_const _).mul (moderate_growthBound n M))).add (moderate_const _)
    let A : ℕ → ℝ := fun m => 1 + ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) +
      ∑ x : ι, 2 * (S x).frame.height
    have hA : Moderate A := ((moderate_const 1).add ((moderate_const _).mul
      ((moderate_id.pow 2).add (moderate_const 1)))).add (moderate_const _)
    have hh (x : ι) : 0 < (S x).frame.height := (S x).frame.height_pos
    have hΛ1 (m : ℕ) : 0 ≤
        ∑ x : ι, |w x * planeMass (S x).frame.dir| * (K x * growthBound n M m) :=
      sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hK x)
        (zero_le_one.trans (one_le_growthBound n M m)))
    refine tendsto_coefficients (J := 2 * M) (r := r) (ρ := 1 / 2) (ε := min ε₁ ε₂) (Λ := Λ)
      (A := A) (F := fun m l => l * ∑ x : ι, w x * (S x).drift m (ε x * l)) (G := G) (D := D)
      (by norm_num) (by norm_num) (lt_min hε₁ hε₂) hΛ hA
      (Eventually.of_forall fun m l hl hAl _ => ?_) ?_
      (fun l hl hle => h2 l hl (hle.trans (min_le_right _ _))) (by omega)
    · have hP : (shortLength n (m ^ 2) : ℝ) = (n + 1) * ((m : ℝ) ^ 2 + 1) := by
        rw [shortLength]
        push_cast
        ring
      have hsum0 : 0 ≤ ∑ x : ι, 2 * (S x).frame.height :=
        sum_nonneg fun x _ => by have := hh x; positivity
      have h4 (x : ι) := h3 x m l hl (by
        rw [hP]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hl.le) hAl
        exact le_add_of_nonneg_right hsum0) (by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hl.le) hAl
        have h5 := single_le_sum (f := fun x : ι => 2 * (S x).frame.height)
          (fun x _ => by have := hh x; positivity) (mem_univ x)
        have h6 : 0 ≤ 1 + ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) := by positivity
        simp only [A]
        linarith)
      have h5 : l * ∑ x : ι, w x * (S x).drift m (ε x * l) -
        ∑ j ∈ range (2 * M + 1), q m j * l ^ j =
          ∑ x : ι, w x * planeMass (S x).frame.dir * (l * (S x).frame.driftSum (B' x) m (ε x * l) -
            ∑ j ∈ range (2 * M + 1),
              signFactor (ε x) j * (S x).frame.orderCoeff (B' x) M m j * l ^ j) := by
        simp only [q, mul_sub, sum_sub_distrib, SingleGap.drift, mul_sum, sum_mul]
        rw [sum_comm (s := range (2 * M + 1))]
        congr 1 <;> refine sum_congr rfl fun x _ => ?_
        · ring
        · exact sum_congr rfl fun j _ => by ring
      rw [h5]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hl' := pow_nonneg hl.le (2 * M + 1)
      calc _ ≤ ∑ x : ι, |w x * planeMass (S x).frame.dir| * (K x * growthBound n M m *
            l ^ (2 * M + 1)) := sum_le_sum fun x _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (h4 x) (abs_nonneg _)
        _ = (∑ x : ι, |w x * planeMass (S x).frame.dir| * (K x * growthBound n M m)) *
            l ^ (2 * M + 1) := by
            rw [sum_mul]
            exact sum_congr rfl fun x _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hl'
    · filter_upwards [h1] with m hm l hl hle
      refine (hm l hl (hle.trans (min_le_left _ _))).trans ?_
      have h4 := exp_neg_sq_le_pow hκ (2 * M + r + 1) m
      calc C * Real.exp (-(κ * (m : ℝ) ^ 2)) ≤ |C| * Real.exp (-(κ * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * (Real.exp (((2 * M + r + 1 : ℕ) : ℝ) ^ 2 / (4 * κ)) *
            (1 / 2) ^ ((2 * M + r + 1) * m)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = |C| * Real.exp (((2 * M + r + 1 : ℕ) : ℝ) ^ 2 / (4 * κ)) *
            (1 / 2) ^ ((2 * M + r + 1) * m) := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hΛ1 m)) (by positivity)
  -- the expansion of the normalized moment
  obtain ⟨Λ₁, m₁, hΛ₁, h1⟩ := hodd i
  obtain ⟨C, m₃, hC, h3⟩ := exists_moment_sum_error ha ha0 B hR (2 * i + 1)
  refine odd_reading_eq hc (n := i) (Λ := fun m => Λ₁ m + C) (hΛ₁.add (moderate_const C))
    (τ := fun m j => ∑ x, w x * (S x).meshCoeff M m j) ?_ ?_
  · refine (hq.const_mul (heatFactor i)).congr fun m => ?_
    simp only [q, mul_sum, SingleGap.meshCoeff, NormalFrame.meshCoeff, signFactor_odd, one_mul]
    exact sum_congr rfl fun x _ => by ring
  · filter_upwards [eventually_ge_atTop (max m₃ m₁)] with m hm
    exact (h1 m ((le_max_right _ _).trans hm)).of_close hC fun N hN =>
      h3 m ((le_max_left _ _).trans hm) N hN

/-- **The odd part of the sum over all orders**, if every order of maximal radius has exactly one
vanishing weight. -/
theorem exists_oddApprox_orders (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (s : Finset (Equiv.Perm (Fin n))) (hs : ∀ σ ∈ s, (B σ).radius = R)
    (hs' : ∀ σ ∉ s, (B σ).radius < R) (S : ∀ σ : s, SingleGap (B σ))
    (hw : ∀ σ : s, ∀ l ≠ (S σ).gap₀, 0 < (B σ).weight l) (i : ℕ) :
    ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox (2 * i + 1) m (Λ m) (fun j => ∑ σ : s, 1 * (S σ).meshCoeff (i + 1) m j) fun N =>
        ∑ σ, mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g := by
  classical
  choose Λ₁ m₁ hΛ₁ h1 using fun σ : s => exists_oddApprox_single ha hb hV (S σ) (hw σ) i
  choose! Λ₂ m₂ hΛ₂ h2 using fun (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ univ \ s) =>
    exists_oddApprox_small ha (B σ) (hs' σ (mem_sdiff.mp hσ).2) (2 * i + 1)
  refine ⟨fun m => ∑ σ : s, Λ₁ σ m + ∑ σ ∈ univ \ s, Λ₂ σ m,
    max (univ.sup m₁) ((univ \ s).sup m₂),
      (moderate_sum _ fun σ _ => hΛ₁ σ).add (moderate_sum _ hΛ₂), fun m hm => ?_⟩
  have hm1 := (le_max_left _ _).trans hm
  have hm2 := (le_max_right _ _).trans hm
  have h3 := (oddApprox_sum univ fun σ _ => h1 σ m ((Finset.le_sup (mem_univ σ)).trans hm1)).add
    (oddApprox_sum (univ \ s) fun σ hσ => h2 σ hσ m ((Finset.le_sup hσ).trans hm2))
  have h4 (N : ℕ) : ∑ σ : s, mesh N ^ n * ∑ g ∈ gapSet (σ : Equiv.Perm (Fin n)) N,
      gapTerm a σ (B σ).radius m N g + ∑ σ ∈ univ \ s, mesh N ^ n * ∑ g ∈ gapSet σ N,
        gapTerm a σ R m N g = ∑ σ, mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g := by
    rw [← sum_sdiff (subset_univ s), add_comm]
    congr 1
    rw [← sum_coe_sort s]
    exact sum_congr rfl fun σ _ => by rw [hs σ σ.2]
  simpa only [h4, sum_const_zero, add_zero, one_mul] using h3

end HearingTetrahedra.InsertionGerm
