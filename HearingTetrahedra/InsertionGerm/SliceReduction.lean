import HearingTetrahedra.InsertionGerm.HalfLineTail
import HearingTetrahedra.InsertionGerm.SliceSums

/-!
# Reduction of one order to one-dimensional sums

For an order with a single vanishing weight, the sum over the gap vectors is, up to every power of
the mesh, a sum of averages of one-dimensional Gaussians: one for each short exceptional gap, and
one half-line of them if the exceptional point is on the sphere.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- Elementary bounds on long dyadic ranges. -/
theorem exists_block_bounds (n J : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (D : ℝ) (m₀ : ℕ), 0 ≤ D ∧
    ∀ m ≥ m₀, ∀ N, InBlock J m N → 0 < N ∧ mesh N ≤ 1 / 2 ∧
      shortLength n (m ^ 2) * mesh N ^ 2 ≤ 1 / 4 ∧ 1 ≤ mesh N * N ∧
        ((m : ℝ) ^ 2 + 1) * mesh N ≤ 1 ∧ (m : ℝ) ^ 2 + 1 ≤ N ∧
        N * (mesh N ^ (J + 3) + Real.exp (-(c * (m : ℝ) ^ 2))) ≤ D * mesh N ^ (J + 1) := by
  obtain ⟨D₁, hD₁, h4⟩ := exists_tail_le J 1 hc
  have hmod : Moderate fun m => 4 * ((n + 1 : ℝ) * ((m : ℝ) ^ 2 + 1)) :=
    (moderate_const 4).mul ((moderate_const _).mul ((moderate_id.pow 2).add (moderate_const 1)))
  obtain ⟨m₀, h6⟩ := hmod.eventually_mesh_le J one_pos
  refine ⟨1 + D₁, m₀, by positivity, fun m hm N hN => ?_⟩
  have h6 := h6 m hm N hN
  have hN0 : 0 < N := (Nat.two_pow_pos m).trans_le hN.1
  have ht := mesh_pos hN0
  have ht1 : mesh N ≤ 1 := mesh_le_one N
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  rw [abs_of_nonneg (by positivity)] at h6
  have h4 := h4 m N hN
  rw [pow_one] at h4
  set t := mesh N with htdef
  have hone : (m : ℝ) ^ 2 + 1 ≤ (n + 1 : ℝ) * ((m : ℝ) ^ 2 + 1) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hone' : (m : ℝ) ^ 2 + 1 ≥ 1 := le_add_of_nonneg_left (sq_nonneg _)
  have htN : t ^ 2 * N = 1 := by
    rw [htdef, mesh_sq]
    exact inv_mul_cancel₀ (by positivity)
  have hinv : 1 ≤ t * N := by nlinarith
  have hwin : ((m : ℝ) ^ 2 + 1) * t ≤ 1 := by nlinarith
  refine ⟨hN0, by nlinarith, ?_, hinv, hwin, ?_, ?_⟩
  · have hPeq : ((shortLength n (m ^ 2) : ℕ) : ℝ) = (n + 1) * ((m : ℝ) ^ 2 + 1) := by
      rw [shortLength]
      push_cast
      ring
    rw [hPeq]
    nlinarith [mul_le_mul_of_nonneg_right h6 ht.le]
  · calc (m : ℝ) ^ 2 + 1 ≤ ((m : ℝ) ^ 2 + 1) * (t * N) :=
          le_mul_of_one_le_right (by positivity) hinv
      _ = ((m : ℝ) ^ 2 + 1) * t * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right hwin (by positivity)
      _ = N := one_mul _
  · have hp3 : t ^ (J + 3) * N = t ^ (J + 1) := by
      rw [pow_add t (J + 1) 2, mul_assoc, htN, mul_one]
    rw [mul_add, mul_comm _ (t ^ _), hp3, mul_comm _ (Real.exp _), add_mul, one_mul]
    exact add_le_add_right h4 _

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

/-- The places of a slice. -/
def places (_F : NormalFrame a σ k l₀ d) (m g : ℕ) : Fin (n + 1) → ℕ :=
  place σ k (m ^ 2) (slice l₀ m g)

/-- The average of one Gaussian summand for a short exceptional gap. -/
def nearMean (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m g : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (shortRecord (m ^ 2) a (F.places m g) (cutDrift B k) ω).toReal *
    nearGauss (shortLength n (m ^ 2))
      (g * F.height - normalShift (shortLength n (m ^ 2)) F.normal ω)
      t ∂bridgeProb V

/-- The average of the half-line of Gaussian summands for long exceptional gaps. -/
def farMean (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (shortRecord (m ^ 2) a (F.places m (m ^ 2 + 1)) (cutDrift B k) ω).toReal *
    farGauss F.height (shortLength n (m ^ 2))
      ((m ^ 2 + 1 : ℕ) - normalShift (shortLength n (m ^ 2)) F.normal ω / F.height) t ∂bridgeProb V

open Classical in
/-- The one-dimensional sums of an order. -/
def reduced (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) (t : ℝ) : ℝ :=
  planeMass F.dir * (∑ g ∈ range (m ^ 2 + 1), (if Admissible σ (slice l₀ m g) then
    Real.exp (-(g * B.slack l₀)) * F.nearMean B m g t else 0) +
      if B.slack l₀ = 0 then F.farMean B m t else 0)

/-- Summation over the box of the full lines, uniformly in the exceptional gap. -/
theorem exists_value_sum (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (hV : finrank ℝ V = n) (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (M : ℕ)
    (D : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (m N : ℕ) (S : Fin (n + 1) → ℕ) (u : V) (g : ℕ), 0 < N →
      ⟪u, F.normal⟫ = 0 → ‖mesh N • u‖ ≤ D →
      mesh N ≤ 1 / 2 → shortLength n (m ^ 2) * mesh N ^ 2 ≤ 1 / 4 →
        |mesh N ^ (d + 1) * ∑ h ∈ F.box B m N, F.value B m N S u g h -
          planeMass F.dir * ∫ ω, (shortRecord (m ^ 2) a S (cutDrift B k) ω).toReal *
            nearGauss (shortLength n (m ^ 2))
              (g * F.height - normalShift (shortLength n (m ^ 2)) F.normal ω) (mesh N)
                ∂bridgeProb V| ≤ C * (mesh N ^ M + Real.exp (-(c * (m : ℝ) ^ 2))) := by
  have hh := F.height_pos
  set v := cutDirection a σ k l₀ with hv
  have hhne : F.height ≠ 0 := hh.ne'
  obtain ⟨C, c, hC, hc, h⟩ := exists_line_reduction a (cutDrift B k)
    (F.linearIndependent_dir ha hb) (hV.trans F.dim) F.norm_normal F.inner_normal M
    (A := 2 * (‖v‖ ^ 2 / F.height ^ 2) + 2 * D ^ 2) (by positivity)
  refine ⟨C, c, hC, hc, fun m N S u g hN hu hD ht hPt => ?_⟩
  have h1 := h (m ^ 2) (shortLength n (m ^ 2)) N S (fun i => originShift B N (F.gap i)) m
    (F.box B m N) ((g : ℝ) • v + u) (by rw [shortLength]; positivity) hN ht hPt ?_
    (Nat.cast_nonneg m)
    fun h hh => (mem_boxPoints (mesh_pos hN) _ _ _ _).mpr
      ⟨hh, fun i hi => absurd hi (notMem_empty i)⟩
  · have h2 : ⟪(g : ℝ) • v + u, F.normal⟫ = g * F.height := by
      rw [inner_add_left, hu, add_zero]
      exact real_inner_smul_left _ _ _
    rw [h2] at h1
    exact h1
  · have h2 : ⟪mesh N • ((g : ℝ) • v + u), F.normal⟫ = mesh N * g * F.height := by
      rw [smul_add, inner_add_left, real_inner_smul_left u, hu, mul_zero, add_zero, smul_smul,
        real_inner_smul_left]
      rfl
    have h4 : ‖mesh N • ((g : ℝ) • v + u)‖ ^ 2 ≤ 2 * ((mesh N * g) ^ 2 * ‖v‖ ^ 2) + 2 * D ^ 2 := by
      have h5 : ‖mesh N • ((g : ℝ) • v + u)‖ ≤ |mesh N * g| * ‖v‖ + D := by
        rw [smul_add, smul_smul]
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hD)
        rw [norm_smul, Real.norm_eq_abs]
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      have h7 : (|mesh N * g| * ‖v‖) ^ 2 = (mesh N * g) ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (|mesh N * g| * ‖v‖ - D)]
    refine h4.trans ?_
    rw [h2]
    have h3 : (mesh N * g) ^ 2 * ‖v‖ ^ 2 =
        ‖v‖ ^ 2 / F.height ^ 2 * (mesh N * g * F.height) ^ 2 := by
      field_simp
    rw [h3]
    have h8 : 0 ≤ ‖v‖ ^ 2 / F.height ^ 2 := by positivity
    have h9 : 0 ≤ D ^ 2 * (mesh N * g * F.height) ^ 2 := by positivity
    nlinarith

/-- The total increment in the normal direction has an exponential moment. -/
theorem normalShift_sq_le {P N : ℕ} (hPt : P * mesh N ^ 2 ≤ 1 / 4) {e : V} (he : ‖e‖ = 1)
    (ω : BridgeSpace V) :
    normalShift P e ω ^ 2 * mesh N ^ 2 ≤ ∑ c, total (V := V) P ω c ^ 2 / 6 := by
  have h1 : ⟪pathTotal P ω, e⟫ ^ 2 ≤ ‖pathTotal P ω‖ ^ 2 := by
    have h2 := abs_real_inner_le_norm (pathTotal P ω) e
    rw [he, mul_one] at h2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 : 0 ≤ ∑ c, total (V := V) P ω c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hPt h3
  have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (mesh N))
  rw [norm_sq_pathTotal] at h5
  rw [normalShift, ← Finset.sum_div]
  nlinarith

/-- Truncation of the half-line for the averages. -/
theorem exists_farMean_error (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ m N : ℕ, 0 < N → shortLength n (m ^ 2) * mesh N ^ 2 ≤ 1 / 4 →
      |∑ j ∈ range (⌊m / mesh N⌋₊ + 1),
        (∫ ω, (shortRecord (m ^ 2) a (F.places m (m ^ 2 + 1)) (cutDrift B k) ω).toReal *
          nearGauss (shortLength n (m ^ 2)) (((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height -
            normalShift (shortLength n (m ^ 2)) F.normal ω) (mesh N) ∂bridgeProb V) -
              F.farMean B m (mesh N)| ≤
        C / mesh N * Real.exp (-(c * (m : ℝ) ^ 2)) := by
  obtain ⟨CW, hCW, hW⟩ := exists_weightData a (cutDrift B k)
  have hh : 0 < F.height := F.height_pos
  refine ⟨8 * inverseSquares / F.height ^ 2 * CW, F.height ^ 2 / 4,
    by have := inverseSquares_nonneg; positivity, by positivity, fun m N hN hPt => ?_⟩
  set P := shortLength n (m ^ 2) with hP
  have hP0 : 0 < P := by rw [hP, shortLength]; positivity
  have ht := mesh_pos hN
  set t := mesh N with htdef
  obtain ⟨-, W, hvec, hweight⟩ := hW (m ^ 2) P (F.places m (m ^ 2 + 1)) hP0
  have hw (ω) : (shortRecord (m ^ 2) a (F.places m (m ^ 2 + 1)) (cutDrift B k) ω).toReal =
      W.weight ω := by rw [hweight]
  have hPt' : (P : ℝ) * t ^ 2 ≤ 1 / 2 := by linarith
  have hP1 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  set A : ℝ := ((m ^ 2 + 1 : ℕ) : ℝ) with hA
  have hA1 : 1 ≤ A := by rw [hA]; push_cast; nlinarith [sq_nonneg (m : ℝ)]
  set T := ⌊m / t⌋₊ + 1 with hT
  have hmT : (m : ℝ) ≤ t * T := by
    rw [mul_comm, ← div_le_iff₀ ht, hT]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  let x := normalShift (V := V) P F.normal
  have hx : Measurable x := measurable_normalShift P F.normal
  let E : BridgeSpace V → ℝ := fun ω => Real.exp (∑ c, W.vec ω c ^ 2 / 6)
  have hxE (ω) : Real.exp (x ω ^ 2 * t ^ 2) ≤ E ω := by
    simp only [E, hvec]
    exact Real.exp_le_exp.mpr (normalShift_sq_le hPt F.norm_normal ω)
  have hE1 (ω) : 1 ≤ E ω := Real.one_le_exp (Finset.sum_nonneg fun c _ => by positivity)
  have hy (j : ℕ) (ω) : ((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height - x ω =
      F.height * (A + j) - x ω := by
    rw [hA]
    push_cast
    ring
  have hnear (j : ℕ) : Integrable (fun ω => W.weight ω *
      nearGauss P (((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height - x ω) t) (bridgeProb V) := by
    refine (W.integrable_mul ((measurable_nearGauss P t).comp (hx.const_sub _))
      (A := 2 * t) (by positivity) fun ω => ?_).1
    obtain ⟨h0, h1⟩ := scaledMesh_le ht.le hPt'
    change |nearGauss P (((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height - x ω) t| ≤ 2 * t * E ω
    rw [nearGauss, abs_mul, abs_of_nonneg h0, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h1 ((Real.exp_le_one_iff.mpr (by
      simp only [neg_nonpos]; positivity)).trans (hE1 ω)) (Real.exp_pos _).le (by positivity)
  let φ : BridgeSpace V → ℝ := fun ω => ∑ j ∈ range T, nearGauss P (F.height * (A + j) - x ω) t -
    farGauss F.height P (A - x ω / F.height) t
  have hfarm : Measurable fun ω => farGauss F.height P (A - x ω / F.height) t :=
    (measurable_farGauss hP1 ht hPt' hh hA1).comp hx
  have hφm : Measurable φ := (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_nearGauss P t).comp (hx.const_sub _)).sub hfarm
  set b := 8 * inverseSquares / (F.height ^ 2 * t) * Real.exp (-(F.height ^ 2 / 4 * (m : ℝ) ^ 2))
    with hb
  have hb0 : 0 ≤ b := by have := inverseSquares_nonneg; positivity
  have hφ (ω) : |φ ω| ≤ b * E ω := by
    refine (farGauss_sub_sum_le hP1 ht hPt' hh hA1 (Nat.cast_nonneg m) hmT).trans ?_
    rw [hb, mul_assoc]
    have := inverseSquares_nonneg
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hxE ω) (Real.exp_pos _).le)
      (by positivity)
  obtain ⟨h1, h2⟩ := W.integrable_mul hφm hb0 hφ
  have hsum : Integrable (fun ω => ∑ j ∈ range T, W.weight ω *
      nearGauss P (((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height - x ω) t) (bridgeProb V) :=
    integrable_finsetSum _ fun j _ => hnear j
  have hfar : Integrable (fun ω => W.weight ω *
      farGauss F.height P (A - x ω / F.height) t) (bridgeProb V) := by
    refine (hsum.sub h1).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [φ, Pi.sub_apply, hy, mul_sub, mul_sum]
    ring
  have h3 : ∑ j ∈ range T, (∫ ω, (shortRecord (m ^ 2) a (F.places m (m ^ 2 + 1))
      (cutDrift B k) ω).toReal * nearGauss P (((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height -
        normalShift P F.normal ω) t ∂bridgeProb V) - F.farMean B m t =
          ∫ ω, W.weight ω * φ ω ∂bridgeProb V := by
    rw [farMean]
    simp only [hw, ← hP]
    rw [← integral_finsetSum _ fun j _ => hnear j]
    change _ - ∫ ω, W.weight ω * farGauss F.height P (A - x ω / F.height) t ∂bridgeProb V = _
    rw [← integral_sub hsum hfar]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [φ, hy, mul_sub, mul_sum]
  rw [h3]
  refine h2.trans (le_of_eq ?_)
  rw [hb]
  field_simp

/-- **Summation over a long exceptional gap.**  The weights of the ball are not used. -/
theorem exists_far_sum_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (J : ℕ) (D : ℝ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N, InBlock J m N → ∀ u : V, ⟪u, F.normal⟫ = 0 →
      ‖mesh N • u‖ ≤ D → |∑ j ∈ range (⌊m / mesh N⌋₊ + 1), mesh N ^ (d + 1) * ∑ h ∈ F.box B m N,
        F.value B m N (F.places m (m ^ 2 + 1)) u ((m ^ 2 + 1 + j : ℕ) : ℝ) h -
          planeMass F.dir * F.farMean B m (mesh N)| ≤ C * mesh N ^ (J + 1) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := F.exists_value_sum ha hb hV B (J + 3) D
  obtain ⟨C₃, c₃, hC₃, hc₃, h3⟩ := F.exists_farMean_error B
  obtain ⟨D₁, m₁, hD₁, h4⟩ := exists_block_bounds n J hc₁
  obtain ⟨D₃, m₃, hD₃, h5⟩ := exists_block_bounds n J hc₃
  refine ⟨2 * C₁ * D₁ + |planeMass F.dir| * (C₃ * D₃), max m₁ m₃, by positivity,
    fun m hm N hN u hu hD => ?_⟩
  obtain ⟨hN0, ht2, hPt, htN, hwin, hcount, h4⟩ := h4 m ((le_max_left _ _).trans hm) N hN
  obtain ⟨-, -, -, -, -, -, h5⟩ := h5 m ((le_max_right _ _).trans hm) N hN
  have ht := mesh_pos hN0
  set t := mesh N with htdef
  have hN1 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hT : ((⌊m / t⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * N := by
    have h7 : (⌊m / t⌋₊ : ℝ) ≤ m / t := Nat.floor_le (by positivity)
    have h8 : m / t ≤ N := by
      rw [div_le_iff₀ ht]
      have h9 : (m : ℝ) ≤ m ^ 2 + 1 := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
      have h10 : (m : ℝ) ^ 2 + 1 ≤ N * t := by
        have h11 : (N : ℝ) * t ^ 2 = 1 := by
          rw [htdef, mesh_sq]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN0.ne')
        calc (m : ℝ) ^ 2 + 1 = ((m : ℝ) ^ 2 + 1) * t * (N * t) := by
              linear_combination (-((m : ℝ) ^ 2 + 1)) * h11
          _ ≤ 1 * (N * t) := mul_le_mul_of_nonneg_right hwin (by positivity)
          _ = N * t := one_mul _
      exact h9.trans h10
    push_cast
    nlinarith [sq_nonneg (m : ℝ)]
  set T := ⌊m / t⌋₊ + 1
  let mean : ℕ → ℝ := fun j => ∫ ω, (shortRecord (m ^ 2) a (F.places m (m ^ 2 + 1))
    (cutDrift B k) ω).toReal * nearGauss (shortLength n (m ^ 2))
      (((m ^ 2 + 1 + j : ℕ) : ℝ) * F.height -
        normalShift (shortLength n (m ^ 2)) F.normal ω) t ∂bridgeProb V
  set E₁ := t ^ (J + 3) + Real.exp (-(c₁ * (m : ℝ) ^ 2))
  have hE0 : 0 ≤ E₁ := by positivity
  have h7 : |∑ j ∈ range T, t ^ (d + 1) * ∑ h ∈ F.box B m N,
      F.value B m N (F.places m (m ^ 2 + 1)) u ((m ^ 2 + 1 + j : ℕ) : ℝ) h -
        planeMass F.dir * ∑ j ∈ range T, mean j| ≤ T * (C₁ * E₁) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
      h1 m N (F.places m (m ^ 2 + 1)) u (m ^ 2 + 1 + j) hN0 hu hD ht2 hPt).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  have h9 : |planeMass F.dir * ∑ j ∈ range T, mean j - planeMass F.dir * F.farMean B m t| ≤
      |planeMass F.dir| * (C₃ / t * Real.exp (-(c₃ * (m : ℝ) ^ 2))) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h3 m N hN0 hPt) (abs_nonneg _)
  have h10 : C₃ / t * Real.exp (-(c₃ * (m : ℝ) ^ 2)) ≤ C₃ * D₃ * t ^ (J + 1) := by
    have h11 : 1 / t ≤ N := by
      rw [div_le_iff₀ ht]
      linarith
    have h12 : N * Real.exp (-(c₃ * (m : ℝ) ^ 2)) ≤ D₃ * t ^ (J + 1) :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hN1).trans h5
    calc C₃ / t * Real.exp (-(c₃ * (m : ℝ) ^ 2)) =
          C₃ * (1 / t * Real.exp (-(c₃ * (m : ℝ) ^ 2))) := by ring
      _ ≤ C₃ * (N * Real.exp (-(c₃ * (m : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le) hC₃
      _ ≤ C₃ * (D₃ * t ^ (J + 1)) := mul_le_mul_of_nonneg_left h12 hC₃
      _ = _ := by ring
  have h12 : T * (C₁ * E₁) ≤ 2 * C₁ * D₁ * t ^ (J + 1) := by
    calc T * (C₁ * E₁) ≤ 2 * N * (C₁ * E₁) :=
          mul_le_mul_of_nonneg_right hT (mul_nonneg hC₁ hE0)
      _ = 2 * C₁ * (N * E₁) := by ring
      _ ≤ 2 * C₁ * (D₁ * t ^ (J + 1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  refine (abs_sub_le _ _ _).trans ((add_le_add h7 h9).trans ?_)
  calc _ ≤ 2 * C₁ * D₁ * t ^ (J + 1) + |planeMass F.dir| * (C₃ * D₃ * t ^ (J + 1)) :=
        add_le_add h12 (mul_le_mul_of_nonneg_left h10 (abs_nonneg _))
    _ = _ := by ring

end NormalFrame

end HearingTetrahedra.InsertionGerm
