import HearingTetrahedra.InsertionGerm.SignedDrift

/-!
# Expansions of the orders

An order of maximal radius with a single vanishing weight has an expansion whose odd coefficients
are the coefficients of its sum of exponentials in the drift, up to the universal factors of the
heat kernel.  Orders of smaller radius do not contribute.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw NormalFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The odd coefficients of the reduced sums in the mesh. -/
def NormalFrame.meshCoeff {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (M m i : ℕ) : ℝ :=
  planeMass F.dir * (heatFactor i * F.orderCoeff B M m (2 * i + 1))

/-- An order with a single exceptional gap.  All other points are on the sphere. -/
structure SingleGap (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) where
  /-- The gap in which the circle is cut. -/
  cut : Fin (n + 1)
  /-- The exceptional gap. -/
  gap₀ : Fin (n + 1)
  /-- The number of gaps along full lines. -/
  dim : ℕ
  /-- The directions with their normal. -/
  frame : NormalFrame a σ cut gap₀ dim
  /-- The cut gap is not the exceptional gap. -/
  cut_ne : cut ≠ gap₀
  /-- The exceptional gap has weight zero. -/
  weight_gap : B.weight gap₀ = 0
  /-- The other points are on the sphere. -/
  slack_zero : ∀ l ≠ gap₀, B.slack l = 0

namespace SingleGap

variable {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (S : SingleGap B)

/-- The odd coefficients of an order in the mesh. -/
def meshCoeff (M m i : ℕ) : ℝ :=
  S.frame.meshCoeff B M m i

/-- The sum of exponentials in the drift times the mass of the hyperplane. -/
def drift (m : ℕ) (l : ℝ) : ℝ := planeMass S.frame.dir * S.frame.driftSum B m l

end SingleGap

/-- Splitting a sum over an even range. -/
theorem sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ range (2 * M), f j = ∑ i ∈ range M, (f (2 * i) + f (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- **The expansion of the reduced sums.** -/
theorem exists_oddApprox_reduced {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (i : ℕ) :
    ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox (2 * i + 1) m (Λ m) (F.meshCoeff B (i + 1) m) fun N =>
        F.reduced B m (mesh N) := by
  set M := i + 1 with hM
  have hh : 0 < F.height := F.height_pos
  obtain ⟨K, hK, h2⟩ := F.exists_reduced_expansion B M
  obtain ⟨K', hK', h3⟩ := F.exists_coeff_bound B M
  have hmod : Moderate fun m => 2 * ((n + 1 : ℝ) * ((m : ℝ) ^ 2 + 1)) + 2 * F.height :=
    ((moderate_const 2).mul ((moderate_const _).mul
      ((moderate_id.pow 2).add (moderate_const 1)))).add (moderate_const _)
  obtain ⟨m₂, h4⟩ := hmod.eventually_mesh_le (2 * i + 1) one_pos
  let D := |planeMass F.dir| * K' * (1 + ∑ j ∈ range M, |heatFactor j|)
  have hD : 0 ≤ D := by positivity
  refine ⟨fun m => (K + D) * growthBound n M m, m₂,
    (moderate_const _).mul (moderate_growthBound n M), fun m hm => ?_⟩
  have hg := one_le_growthBound n M m
  let p : ℕ → ℝ := fun j => if j = 0 then planeMass F.dir * F.constCoeff B m else
    if Even j then 0 else F.meshCoeff B M m (j / 2)
  have hodd (j : ℕ) : p (2 * j + 1) = F.meshCoeff B M m j := by
    have h5 : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
    simp only [p]
    rw [if_neg (Nat.succ_ne_zero _), if_neg h5, show (2 * j + 1) / 2 = j by omega]
  have heven (j : ℕ) (hj : j ≠ 0) : p (2 * j) = 0 := by
    simp only [p]
    rw [if_neg (by omega), if_pos (even_two_mul j)]
  have hp0 : p 0 = planeMass F.dir * F.constCoeff B m := if_pos rfl
  have hpc {x y : ℝ} (hx : |x| ≤ K' * growthBound n M m)
      (hy : |y| ≤ 1 + ∑ j ∈ range M, |heatFactor j|) :
      |planeMass F.dir * (y * x)| ≤ (K + D) * growthBound n M m := by
    rw [abs_mul, abs_mul]
    calc _ ≤ |planeMass F.dir| * ((1 + ∑ j ∈ range M, |heatFactor j|) *
          (K' * growthBound n M m)) := by gcongr
      _ = D * growthBound n M m := by simp only [D]; ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨p, fun j hj => ?_, fun j _ => hodd j, fun N hN => ?_⟩
  · have hj' := mem_range.mp hj
    rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
    · by_cases hr : r = 0
      · rw [hr, mul_zero, hp0, ← one_mul (F.constCoeff B m)]
        refine hpc (h3 m).1 ?_
        rw [abs_one]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
      · rw [heven r hr, abs_zero]
        positivity
    · rw [hodd]
      refine hpc ((h3 m).2 _) ?_
      have h5 := single_le_sum (f := fun j => |heatFactor j|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (by omega : r < M))
      linarith
  · have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
    have ht := mesh_pos hN0
    have ht1 := mesh_le_one N
    have h5 := h4 m hm N hN
    rw [abs_of_nonneg (by positivity)] at h5
    have hP : (shortLength n (m ^ 2) : ℝ) = (n + 1) * ((m : ℝ) ^ 2 + 1) := by
      rw [shortLength]
      push_cast
      ring
    have hq0 : 0 ≤ ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) * mesh N := by positivity
    have hq1 : 0 ≤ 2 * F.height * mesh N := by positivity
    have h6 := h2 m (mesh N) ⟨ht, ht1⟩ (by rw [hP]; linarith) (by linarith)
    have h7 : ∑ j ∈ range (2 * i + 1 + 1), p j * mesh N ^ j = planeMass F.dir * F.constCoeff B m +
        ∑ j ∈ range M, F.meshCoeff B M m j * mesh N ^ (2 * j + 1) := by
      rw [show 2 * i + 1 + 1 = 2 * M by omega, sum_range_two_mul, sum_add_distrib]
      congr 1
      · rw [hM, sum_range_succ', mul_zero, hp0, pow_zero, mul_one, sum_eq_zero fun j _ => by
          rw [heven _ (Nat.succ_ne_zero j), zero_mul], zero_add]
      · exact sum_congr rfl fun j _ => by rw [hodd]
    rw [h7]
    refine h6.trans ?_
    have h8 : mesh N ^ (2 * M + 1) ≤ mesh N ^ (2 * i + 1 + 1) :=
      pow_le_pow_of_le_one ht.le ht1 (by omega)
    have h9 : 0 ≤ growthBound n M m := by linarith
    calc _ ≤ K * growthBound n M m * mesh N ^ (2 * i + 1 + 1) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) h9) (pow_nonneg ht.le _)

/-- **The expansion of an order with a single vanishing weight.** -/
theorem exists_oddApprox_single (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (S : SingleGap B)
    (hw : ∀ l ≠ S.gap₀, 0 < B.weight l) (i : ℕ) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox (2 * i + 1) m (Λ m) (S.meshCoeff (i + 1) m) fun N =>
        mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g := by
  obtain ⟨C, m₁, hC, h1⟩ := S.frame.exists_reduced_error ha hb hV S.cut_ne B (hw _ S.cut_ne)
    S.weight_gap hw (2 * i + 1)
  obtain ⟨Λ, m₂, hΛ, h2⟩ := exists_oddApprox_reduced S.frame B i
  exact ⟨fun m => Λ m + C, max m₁ m₂, hΛ.add (moderate_const _), fun m hm =>
    (h2 m ((le_max_right _ _).trans hm)).of_close hC fun N hN =>
      h1 m ((le_max_left _ _).trans hm) N hN⟩

/-- **Orders of smaller radius do not contribute.** -/
theorem exists_oddApprox_small (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ} (hR : B.radius < R)
    (J : ℕ) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox J m (Λ m) (fun _ => 0) fun N =>
        mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g := by
  have hc : 0 < R ^ 2 - B.radius ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hR B.radius_nonneg two_ne_zero)
  obtain ⟨C, hC, h2⟩ := exists_gapTerm_le ha
  obtain ⟨C', hC', h4⟩ := exists_small_sum a J hC hc
  obtain ⟨m₀, h5⟩ := (moderate_id.pow 2).eventually_mesh_le J one_pos
  have hzero (m : ℕ) : OddApprox J m 0 (fun _ => 0) fun _ => 0 :=
    ⟨fun _ => 0, by simp, by simp, by simp⟩
  refine ⟨fun _ => 0 + C', m₀, moderate_const _, fun m hm =>
    (hzero m).of_close hC' fun N hN => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  rw [sub_zero]
  refine h4 σ R m N _ hN (Finset.Subset.refl _) fun g hg => ?_
  refine (h2 σ B 0 R m N hN0 g hg).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Real.exp_le_exp]
  have h6 := h5 m hm N hN
  rw [abs_of_nonneg (by positivity)] at h6
  have h7 := mul_le_mul_of_nonneg_left (le_of_mul_mesh_le hN0 h6) hc.le
  have h8 : 0 ≤ ∑ l, (g l : ℝ) * B.slack l :=
    sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)
  have h9 := sq_nonneg ‖cutDisplacement B 0 N g‖
  linarith

end HearingTetrahedra.InsertionGerm
