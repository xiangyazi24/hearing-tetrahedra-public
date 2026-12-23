import HearingTetrahedra.Wave.PoleMoment.CircleReading
import HearingTetrahedra.Wave.PoleMoment.OpticalMoment
import HearingTetrahedra.Wave.RowEvaluation.PoleNumerator

/-!
# The numerator of the front on the closed directions of a two-mirror orbit

Two-mirror rows with an optical centre. The density of the front times the coordinate across the
pole is smooth. On the closed directions it is the coordinate times the running wedge term. The
density on the hyperplane of the pole has an explicit value at the central direction.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- The directions off the hyperplane of the pole are dense. -/
theorem dense_poleCoord_ne (τ : ℝ) : Dense {d : Dir | poleCoord τ d ≠ 0} := by
  intro d
  by_cases h : poleCoord τ d = 0
  · let w : ℝ → Dir := fun t => ![d 0, d 1 + t, d 2]
    have hw : Continuous w := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp only [w] <;> fun_prop
    have h0 : w 0 = d := by
      funext i
      fin_cases i <;> simp [w]
    have h1 : Tendsto w (𝓝[≠] 0) (𝓝 d) := by
      have h2 := hw.tendsto 0
      rw [h0] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h3 : poleCoord τ (w t) = poleCoord τ d + t := by
      change d 1 + t - τ * d 2 = d 1 - τ * d 2 + t
      ring
    change poleCoord τ (w t) ≠ 0
    rw [h3, h, zero_add]
    exact ht
  · exact subset_closure h

/-- The numerator is supported where the cutoff is. -/
theorem tsupport_numer {n : Dir → ℂ} (hn : Continuous n) {τ ν ψ φ : ℝ} {bc : Dir → ℝ}
    (h : ∀ v, poleCoord τ v ≠ 0 → n v = twoDensity ν ψ φ bc v * (poleCoord τ v : ℂ)) :
    tsupport n ⊆ tsupport bc := by
  have h1 : IsOpen (support n) := hn.isOpen_support
  refine closure_minimal (fun v hv => ?_) (isClosed_tsupport bc)
  have h2 := (dense_poleCoord_ne τ).open_subset_closure_inter h1 hv
  refine closure_mono (fun w hw => ?_) h2
  intro h3
  refine hw.1 ?_
  rw [h w hw.2, twoDensity, h3]
  simp

/-- The density on the hyperplane of the pole as a function of the directions. -/
def planeNumer (bc : Dir → ℝ) (d : Dir) : ℂ :=
  ((1 / 2 * (bc d * (radialCosine (d 0) (d 1))⁻¹) : ℝ) : ℂ)

/-- On the hyperplane this is the density of the front. -/
theorem planeNumer_plane (bc : Dir → ℝ) :
    (fun p => planeNumer bc (polePlane 1 p)) = poleHalf 1 bc := by
  funext p
  simp only [planeNumer, poleHalf, polePlane, Matrix.cons_val, div_eq_mul_inv]

/-- The density on the hyperplane is smooth and supported where the cutoff is. -/
theorem planeNumer_facts {T : ℝ} (hT : T < 1) {bc : Dir → ℝ} (hbc : ContDiff ℝ ∞ bc)
    (hb : ∀ v ∈ tsupport bc, v 0 ^ 2 + v 1 ^ 2 < T) :
    ContDiff ℝ ∞ (planeNumer bc) ∧ tsupport (planeNumer bc) ⊆ tsupport bc := by
  constructor
  · refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)
    have hO : IsOpen {v : Dir | v 0 ^ 2 + v 1 ^ 2 < T} := isOpen_lt (by fun_prop) continuous_const
    refine contDiff_mul_of_support hO hbc hb fun v hv => ?_
    have h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2 := by
      have h2 : v 0 ^ 2 + v 1 ^ 2 < T := hv
      linarith
    have h2 : ContDiffAt ℝ ∞ (fun v : Dir => 1 - v 0 ^ 2 - v 1 ^ 2) v := by fun_prop
    unfold radialCosine
    exact (ContDiffAt.inv (h2.sqrt h1.ne')
      (Real.sqrt_pos.mpr h1).ne').contDiffWithinAt
  · exact closure_mono fun v hv h => hv (by simp [planeNumer, h])

variable {a b c d : ℝ} {o : OrthonormalBasis (Fin 3) ℝ Point} {ν' : Dir → Point}
  {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}

/-- The numerator on a closed direction. -/
theorem closedNumer_mirror (hd : 0 < d) (hb : 0 < b) {ν ψ φ m u : ℝ} {bc : Dir → ℝ} {n : Dir → ℂ}
    (hn : ∀ v, poleCoord 1 v ≠ 0 → n v = twoDensity ν ψ φ bc v * (poleCoord 1 v : ℂ))
    (hu0 : u ≠ 0) (hu1 : u ^ 2 < 1) (hR : 0 < d * Real.sqrt (1 - u ^ 2) - a * c * u / d)
    (hbc : bc (mirrorClosed a b c d u) = 1)
    (r1 : mirrorRad 1 (mirrorClosed a b c d u) = d * Real.sqrt (1 - u ^ 2) - a * c * u / d)
    (r2 : mirrorRad 2 (mirrorClosed a b c d u) = d * Real.sqrt (1 - u ^ 2) - a * c * u / d)
    (hm : frontDensity ν ψ φ (mirrorClosed a b c d u) = m)
    (c1 : χ (0, -(2 * b * u / d)) = mirrorClosed a b c d u)
    (c2 : J (0, -(2 * b * u / d)) = ((d * (d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 /
      (4 * b ^ 2 * (1 - u ^ 2)) : ℝ) : ℂ))
    (c3 : ⟪ν' (mirrorClosed a b c d u), o 0⟫ = Real.sqrt (1 - u ^ 2)) :
    closedNumer o ν' χ J n (-(2 * b * u / d)) =
      Complex.I * ((-(2 * b * u / d) * (d / (4 * b ^ 2 * Real.sqrt (1 - u ^ 2))) * m : ℝ) : ℂ) := by
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hp : poleCoord 1 (mirrorClosed a b c d u) = -(2 * b * u / d) := by
    change -(b * u) / d - 1 * (b * u / d) = _
    ring
  have hne : poleCoord 1 (mirrorClosed a b c d u) ≠ 0 := by
    rw [hp]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by positivity) hu0) hd.ne')
  rw [closedNumer, c1, c2, c3, hn _ hne, hp, twoDensity, hbc, hm]
  change _ * (Complex.I * ((1 * m / (mirrorRad 1 (mirrorClosed a b c d u) *
    mirrorRad 2 (mirrorClosed a b c d u)) : ℝ) : ℂ) * _) * _ = _
  rw [r1, r2]
  have h4 : 4 * b ^ 2 * (1 - u ^ 2) = 4 * b ^ 2 * Real.sqrt (1 - u ^ 2) ^ 2 := by rw [hs2]
  rw [h4]
  have hRC := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsC := Complex.ofReal_ne_zero.mpr hs.ne'
  have hbC := Complex.ofReal_ne_zero.mpr hb.ne'
  have hdC := Complex.ofReal_ne_zero.mpr hd.ne'
  generalize d * Real.sqrt (1 - u ^ 2) - a * c * u / d = R at hRC ⊢
  generalize Real.sqrt (1 - u ^ 2) = w at hsC ⊢
  push_cast
  field_simp

/-- The density on the hyperplane at the central direction. -/
theorem closedNumer_center (h : MirrorConstants a b c d) {bc : Dir → ℝ} (hbc : bc ![a, 0, 0] = 1)
    (c1 : χ (0, 0) = ![a, 0, 0]) (c2 : J (0, 0) = ((d * d ^ 2 / (4 * b ^ 2) : ℝ) : ℂ))
    (c3 : ⟪ν' ![a, 0, 0], o 0⟫ = 1) :
    closedNumer o ν' χ J (planeNumer bc) 0 = ((d ^ 2 / (8 * b ^ 2) : ℝ) : ℂ) := by
  have hd := h.d_pos.ne'
  have hb := h.b_pos.ne'
  have h1 : radialCosine ((![a, 0, 0] : Dir) 0) ((![a, 0, 0] : Dir) 1) = d :=
    h.radial_center 1 (by decide)
  rw [closedNumer, c1, c2, c3, planeNumer, hbc, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- **From the first moment to the value at the base point.** The constant of the front kernel
cancels the constant of the moment. -/
theorem norm_front_moment_le (e : Point ≃ᵃⁱ[ℝ] Point) {c₀ : Point → ℝ} {c : Point → ℂ}
    {f : ℝ → ℝ} {p₀ p : Point} {κ : ℝ → ℂ} {k : ℝ} (hk : 1 ≤ k) {W : Point × Point → ℂ}
    {s v : ℂ} {C I : ℝ} {N : ℕ}
    (h : ‖baseIntegral e c₀ c f p₀ p κ k W - ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * s * v‖ ≤
      C / k ^ (N + 2) * I) :
    ‖baseIntegral e c₀ c f p₀ p κ k (fun x => W x * (1 * frontConst k)) - s * v‖ ≤
      C / k ^ N * I := by
  have hk0 : 0 < k := by linarith
  have h1 : baseIntegral e c₀ c f p₀ p κ k (fun x => W x * (1 * frontConst k)) =
      baseIntegral e c₀ c f p₀ p κ k W * frontConst k := by
    unfold baseIntegral
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    have h2 : (fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) *
        (W (z, y) * (1 * frontConst k)))) =
        fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * W (z, y)) * frontConst k := by
      funext y
      ring
    rw [h2, gapOp_mul_const]
    ring
  have h2 : ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * frontConst k = 1 := by
    rw [frontConst, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have h3 : (2 * Real.pi / k) ^ 2 * (k ^ 2 / (4 * Real.pi ^ 2)) = 1 := by
      field_simp
      ring
    rw [h3, Complex.ofReal_one]
  have h3 : baseIntegral e c₀ c f p₀ p κ k W * frontConst k - s * v =
      (baseIntegral e c₀ c f p₀ p κ k W - ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * s * v) *
        frontConst k := by
    linear_combination (s * v) * h2
  rw [h1, h3, norm_mul]
  calc _ ≤ C / k ^ (N + 2) * I * k ^ 2 := mul_le_mul h (norm_frontConst_le k) (norm_nonneg _)
        ((norm_nonneg _).trans h)
    _ = C / k ^ N * I := by
        rw [pow_add]
        field_simp

end HearingTetrahedra.Wave.PoleMoment
