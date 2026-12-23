import HearingTetrahedra.Wave.RowEvaluation.LinkPath
import HearingTetrahedra.Wave.RowEvaluation.OrbitReads
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkEvaluation
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection

/-!
# A directed two-mirror orbit as an isolated closed ray

The centre of the orbit is not optical. The front of the active edge has a smooth density, the
chart of the directions comes from the section at the base point, the closed direction is the
only critical one, and the integral over the closed directions is half of the circle integral of
the row. The unfolding through the two mirrors enters as a hypothesis.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- Vectors with the same coordinates in the frame of an azimuth are equal. -/
theorem HasParts.ext {ψ ρ α z : ℝ} {x y : Point} (hx : HasParts ψ x ρ α z)
    (hy : HasParts ψ y ρ α z) : x = y := by
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  rw [radialPart] at x1 y1
  rw [angularPart] at x2 y2
  have h0 := Real.sin_sq_add_cos_sq ψ
  have e0 : x 0 = y 0 := by
    linear_combination Real.cos ψ * (x1.trans y1.symm) - Real.sin ψ * (x2.trans y2.symm) +
      (y 0 - x 0) * h0
  have e1 : x 1 = y 1 := by
    linear_combination Real.sin ψ * (x1.trans y1.symm) + Real.cos ψ * (x2.trans y2.symm) +
      (y 1 - x 1) * h0
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact x3.trans y3.symm

/-- The coordinates of a combination. -/
theorem HasParts.add_smul {ψ ρ α z ρ' α' z' : ℝ} {x y : Point} (hx : HasParts ψ x ρ α z)
    (hy : HasParts ψ y ρ' α' z') (t : ℝ) :
    HasParts ψ (x + t • y) (ρ + t * ρ') (α + t * α') (z + t * z') := by
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rw [← x1, ← y1]
    simp only [radialPart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [← x2, ← y2]
    simp only [angularPart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x3, y3]

/-- **The closed direction is the only critical one.** The phase of the two rays at a later point
of the orbit and at the base point has no other critical direction nearby. -/
theorem exists_two_critical {a d T₀ : ℝ} (hd : 0 < d) (had : a ^ 2 + d ^ 2 = 1) (ha : a ^ 2 < T₀)
    (hT₀ : T₀ < 1) {s : ℝ → ℝ} (hs : SmoothCosineBelow s T₀) {x : ℝ} (hx : 0 < x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ T : ℝ, 0 < T → ∀ v : Dir, ‖v - ![a, 0, 0]‖ < ρ →
      fderiv ℝ (fun w : Dir => T * d * s (w 0 ^ 2 + w 1 ^ 2) +
        x * d * s (w 0 ^ 2 + w 2 ^ 2) + (T + x) * a * w 0) v = 0 → v = ![a, 0, 0] := by
  have hnear : ∀ᶠ v : Dir in 𝓝 ![a, 0, 0], v 0 ^ 2 + v 1 ^ 2 < T₀ ∧ v 0 ^ 2 + v 2 ^ 2 < T₀ := by
    refine (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa)
      |>.and ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ρ, hρ, fun T hT v hv hcrit => ?_⟩
  obtain ⟨h1, h2⟩ := hball (by rwa [dist_eq_norm])
  set f : Dir → ℝ := fun w => T * d * s (w 0 ^ 2 + w 1 ^ 2) +
    x * d * s (w 0 ^ 2 + w 2 ^ 2) + (T + x) * a * w 0 with hf
  have hsd : Differentiable ℝ s := hs.1.differentiable (by simp)
  have hfd : Differentiable ℝ f := by
    rw [hf]
    fun_prop
  have hds (m : ℝ) (hm0 : 0 ≤ m) (hm : m < T₀) : deriv s m = -(1 / (2 * Real.sqrt (1 - m))) := by
    have h3 : s =ᶠ[𝓝 m] fun t => Real.sqrt (1 - t) := by
      have h4 : ∀ᶠ t in 𝓝 m, |t| < T₀ :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by rwa [abs_of_nonneg hm0])
      filter_upwards [h4] with t ht using hs.2 t ht
    have h5 : HasDerivAt (fun t => Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - m))) m :=
      ((hasDerivAt_id m).const_sub 1).sqrt (by simp only [id_eq]; linarith)
    rw [h3.deriv_eq, h5.deriv, neg_div]
  have hds0 (m : ℝ) (hm0 : 0 ≤ m) (hm : m < T₀) : deriv s m ≠ 0 := by
    rw [hds m hm0 hm, neg_ne_zero]
    exact one_div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne')
  -- derivative along a line
  have hline (w : Dir) : HasDerivAt (fun t : ℝ => f (v + t • w))
      (T * d * (deriv s (v 0 ^ 2 + v 1 ^ 2) * (2 * v 0 * w 0 + 2 * v 1 * w 1)) +
        x * d * (deriv s (v 0 ^ 2 + v 2 ^ 2) * (2 * v 0 * w 0 + 2 * v 2 * w 2)) +
        (T + x) * a * w 0) 0 := by
    have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => (v + t • w) i) (w i) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (v i)
      simpa using h3
    have hm (j : Fin 3) : HasDerivAt (fun t : ℝ => (v + t • w) 0 ^ 2 + (v + t • w) j ^ 2)
        (2 * v 0 * w 0 + 2 * v j * w j) 0 := by
      exact (((hc 0).pow 2).add ((hc j).pow 2)).congr_deriv (by simp)
    have hsm (j : Fin 3) : HasDerivAt (fun t : ℝ => s ((v + t • w) 0 ^ 2 + (v + t • w) j ^ 2))
        (deriv s (v 0 ^ 2 + v j ^ 2) * (2 * v 0 * w 0 + 2 * v j * w j)) 0 := by
      have h3 : HasDerivAt s (deriv s (v 0 ^ 2 + v j ^ 2))
          ((v + (0 : ℝ) • w) 0 ^ 2 + (v + (0 : ℝ) • w) j ^ 2) := by
        simpa using (hsd (v 0 ^ 2 + v j ^ 2)).hasDerivAt
      exact h3.comp 0 (hm j)
    exact (((hsm 1).const_mul (T * d)).add ((hsm 2).const_mul (x * d))).add
      ((hc 0).const_mul ((T + x) * a))
  have hzero (w : Dir) :
      T * d * (deriv s (v 0 ^ 2 + v 1 ^ 2) * (2 * v 0 * w 0 + 2 * v 1 * w 1)) +
        x * d * (deriv s (v 0 ^ 2 + v 2 ^ 2) * (2 * v 0 * w 0 + 2 * v 2 * w 2)) +
        (T + x) * a * w 0 = 0 := by
    have h3 : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have h4 : HasFDerivAt f (0 : Dir →L[ℝ] ℝ) (v + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero, ← hcrit]
      exact (hfd v).hasFDerivAt
    have h5 := h4.comp_hasDerivAt 0 h3
    exact (hline w).unique (h5.congr_deriv (by simp))
  have hm1 : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
  have hm2 : 0 ≤ v 0 ^ 2 + v 2 ^ 2 := by positivity
  have hv1 : v 1 = 0 := by
    have h3 := hzero (Pi.single 1 1)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide), mul_zero, mul_one, zero_add,
      add_zero] at h3
    have h4 : T * d * deriv s (v 0 ^ 2 + v 1 ^ 2) ≠ 0 :=
      mul_ne_zero (mul_pos hT hd).ne' (hds0 _ hm1 h1)
    have h5 : T * d * deriv s (v 0 ^ 2 + v 1 ^ 2) * (2 * v 1) = 0 := by linear_combination h3
    simpa using (mul_eq_zero.mp h5).resolve_left h4
  have hv2 : v 2 = 0 := by
    have h3 := hzero (Pi.single 2 1)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide), mul_zero, mul_one, zero_add,
      add_zero] at h3
    have h4 : x * d * deriv s (v 0 ^ 2 + v 2 ^ 2) ≠ 0 :=
      mul_ne_zero (mul_pos hx hd).ne' (hds0 _ hm2 h2)
    have h5 : x * d * deriv s (v 0 ^ 2 + v 2 ^ 2) * (2 * v 2) = 0 := by linear_combination h3
    simpa using (mul_eq_zero.mp h5).resolve_left h4
  have hv0 : v 0 = a := by
    have h3 := hzero (Pi.single 0 1)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), mul_zero, mul_one, add_zero] at h3
    have hm : v 0 ^ 2 < T₀ := by simpa [hv1] using h1
    rw [hv1, hv2] at h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
    rw [hds _ (sq_nonneg _) hm] at h3
    have hw : 0 < Real.sqrt (1 - v 0 ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hw2 : Real.sqrt (1 - v 0 ^ 2) ^ 2 = 1 - v 0 ^ 2 := Real.sq_sqrt (by linarith)
    have h4 : (T + x) * (a * Real.sqrt (1 - v 0 ^ 2) - d * v 0) = 0 := by
      field_simp at h3
      linear_combination h3
    have h5 : a * Real.sqrt (1 - v 0 ^ 2) = d * v 0 := by
      have := (mul_eq_zero.mp h4).resolve_left (add_pos hT hx).ne'
      linarith
    have h6 : v 0 ^ 2 = a ^ 2 := by
      have h7 := congrArg (fun t => t ^ 2) h5
      simp only [mul_pow, hw2] at h7
      linear_combination -h7 - v 0 ^ 2 * had
    have h8 : Real.sqrt (1 - v 0 ^ 2) = d := by
      rw [h6, show 1 - a ^ 2 = d ^ 2 by linear_combination -had, Real.sqrt_sq hd.le]
    rw [h8, mul_comm a] at h5
    exact (mul_left_cancel₀ hd.ne' h5).symm
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- The first centre of the orbit, at the distance `x` from the point of the edge along the
outgoing direction, in the coordinates of the placed wedge. -/
theorem MirrorFrame.hasParts_later {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ a b c d X Y : ℝ}
    {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ A : Point}
    (h : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hA : e A = 0) (x : ℝ) :
    HasParts ψ (e (A + x • G.linearIsometryEquiv (o 0))) (x * d) 0 (x * a) := by
  have h1 : e (A + x • G.linearIsometryEquiv (o 0)) =
      (0 : Point) + x • e.linearIsometryEquiv (G.linearIsometryEquiv (o 0)) := by
    have h2 : e (A + x • G.linearIsometryEquiv (o 0)) =
        e A + e.linearIsometryEquiv (x • G.linearIsometryEquiv (o 0)) := by
      simpa [add_comm] using e.map_vadd A (x • G.linearIsometryEquiv (o 0))
    rw [h2, hA, LinearIsometryEquiv.map_smul]
  have h0 : HasParts ψ (0 : Point) 0 0 0 := by
    refine ⟨?_, ?_, rfl⟩ <;> simp [radialPart, angularPart]
  rw [h1]
  simpa using h0.add_smul h.firstImage x

/-- **A directed two-mirror orbit is an isolated closed ray**, when the centre is not optical.
The prescribed function is half of the circle integral of the row. -/
theorem exists_mirror_fits {r : Row} (ho : r.owner = .c3) (hden : r.key.den r.key.c₀ ≠ 0)
    {δ : ℝ} (hδ : |δ| < Real.pi / 2) (hv : r.fixed.value = r.key.wedge (Real.tan δ))
    (hreg : r.key.den (Real.tan δ) ≠ 0) {L : ℝ} (hL : 0 < L) {a b c d : ℝ}
    (hc : MirrorConstants a b c d) (hb : b = r.key.Q * r.key.skew) {η : ℝ} (hη : η = 1 ∨ η = -1)
    (h0 : a * c / b = η * r.key.c₀) (h1 : (1 - c ^ 2) / b = r.key.c₁)
    (hψ : δ + Real.arctan (η * r.key.c₀) ∈ Ioo 0 r.key.angle)
    (hφ : δ - Real.arctan (η * r.key.c₀) ∈ Ioo 0 r.key.angle)
    {e G : Point ≃ᵃⁱ[ℝ] Point} {x : ℝ} (hx : 0 < x)
    {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point}
    (h : MirrorFrame e (δ + Real.arctan (η * r.key.c₀)) (δ - Real.arctan (η * r.key.c₀))
      a b c d x (L - x) o p₀ G)
    {y : Point} (hy : HasParts (δ + Real.arctan (η * r.key.c₀)) (e y) (x * d) 0 (x * a))
    {P : ℝ → Point} (hP : ∀ T t, P (T + t) - t • G.linearIsometryEquiv (o 0) = P T)
    {n : ℕ} {model : Fin (n + 1) → WaveModel} {place : Fin (n + 1) → Point ≃ᵃⁱ[ℝ] Point}
    {image : (j : Fin (n + 1)) → (model j).images.Element} {delay : Fin (n + 1) → ℝ}
    {center : Fin (n + 2) → Point} (hfirst : center 0 = y)
    (hret : center (Fin.last (n + 1)) = p₀)
    (unfolds : UnfoldsTo P (n + 1) model place image delay center
      (AffineIsometryEquiv.refl ℝ Point) x)
    (hmotion : ∀ z, pathMotion (n + 1) model place image z = G z)
    (hsign : pathSign model image = 1)
    (total : x + x + ∑ j, delay j = L) (front : WedgeFrontKernel) (regular : ModelsRegular) :
    ∃ D : SectionLink n, D.first = (WaveModel.wedge r.key.angle).modes e ∧
      D.firstDelay = x + x ∧ D.model = model ∧ D.place = place ∧ D.delay = delay ∧
      D.center = center ∧ D.base = p₀ ∧ D.frame = o ∧
      D.Fits L fun χ k => rowCircle χ L r k / 2 := by
  obtain ⟨ψ, hψe⟩ : ∃ z, z = δ + Real.arctan (η * r.key.c₀) := ⟨_, rfl⟩
  obtain ⟨φ, hφe⟩ : ∃ z, z = δ - Real.arctan (η * r.key.c₀) := ⟨_, rfl⟩
  rw [← hψe] at h hy hψ
  rw [← hφe] at h hφ
  have hd := hc.d_pos
  have had : a ^ 2 + d ^ 2 = 1 := hc.unit
  have ha1 : a ^ 2 < 1 := by nlinarith
  obtain ⟨T₀, hT₀e⟩ : ∃ z, z = (a ^ 2 + 1) / 2 := ⟨_, rfl⟩
  have haT : a ^ 2 < T₀ := by rw [hT₀e]; linarith
  have hT₀1 : T₀ < 1 := by rw [hT₀e]; linarith
  have hT₀0 : 0 < T₀ := lt_of_le_of_lt (sq_nonneg a) haT
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow hT₀0 hT₀1
  obtain ⟨v₀, hv₀⟩ : ∃ z : Dir, z = ![a, 0, 0] := ⟨_, rfl⟩
  have hsa : s (a ^ 2) = d := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg a)]),
      show 1 - a ^ 2 = d ^ 2 by linear_combination -had, Real.sqrt_sq hd.le]
  -- the closed direction is the direction of the orbit
  have hfirstParts : HasParts ψ (e.linearIsometryEquiv (G.linearIsometryEquiv (o 0))) d 0 a :=
    h.firstImage
  have hν : edgeDir e s ψ v₀ = G.linearIsometryEquiv (o 0) := by
    have h3 : HasParts ψ (rayOut s ψ v₀) d 0 a := by
      have h4 := Real.sin_sq_add_cos_sq ψ
      refine ⟨?_, ?_, ?_⟩
      · simp only [radialPart, rayOut, hv₀, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, zero_mul, sub_zero, hsa]
        linear_combination d * h4
      · simp only [angularPart, rayOut, hv₀, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, zero_mul, sub_zero, hsa]
        ring
      · simp only [rayOut, hv₀, Matrix.cons_val]
    rw [edgeDir, h3.ext hfirstParts, LinearIsometryEquiv.symm_apply_apply]
  -- the later points of the orbit
  have hPx : P x = y := by
    have h3 := unfolds.1
    rw [hfirst] at h3
    exact h3.symm
  have hPparts (T : ℝ) : HasParts ψ (e (P T)) (T * d) 0 (T * a) := by
    have h3 : P T = y + (T - x) • G.linearIsometryEquiv (o 0) := by
      have h4 := hP x (T - x)
      rw [add_sub_cancel, hPx] at h4
      rw [← h4, sub_add_cancel]
    have h5 : e (P T) = e y + (T - x) • e.linearIsometryEquiv (G.linearIsometryEquiv (o 0)) := by
      rw [h3, ← map_smul]
      simpa [add_comm] using e.map_vadd y ((T - x) • G.linearIsometryEquiv (o 0))
    rw [h5]
    have h6 := hy.add_smul hfirstParts (T - x)
    have e1 : x * d + (T - x) * d = T * d := by ring
    have e2 : (0 : ℝ) + (T - x) * 0 = 0 := by ring
    have e3 : x * a + (T - x) * a = T * a := by ring
    rwa [e1, e2, e3] at h6
  have hPstep (T t : ℝ) : P (T + t) - t • edgeDir e s ψ v₀ = P T := by rw [hν]; exact hP T t
  -- the phase at a later point and at the base point
  obtain ⟨ρ₀, hρ₀, hcrit⟩ := exists_two_critical hd had haT hT₀1 hs hx
  have hphase (T : ℝ) : dirPhase (edgeDir e s ψ) (twoShift e s ψ φ) (P T) p₀ =
      fun w : Dir => T * d * s (w 0 ^ 2 + w 1 ^ 2) + x * d * s (w 0 ^ 2 + w 2 ^ 2) +
        (T + x) * a * w 0 := by
    funext w
    obtain ⟨p1, p2, p3⟩ := hPparts T
    obtain ⟨q1, q2, q3⟩ := h.base
    rw [dirPhase_two, inner_rayOut, inner_rayIn, p1, p2, p3, q1, q2, q3]
    ring
  have hsmooth := contDiff_two e hs.1 ψ φ
  obtain ⟨ρc, R, hρc, hR, hclear⟩ := exists_pathClear_at (P := P) (z₁ := p₀)
    (ν := edgeDir e s ψ) (M := twoShift e s ψ φ) hρ₀ hsmooth.1.continuous v₀ hPstep
    (fun T hT w hw hc0 => by
      rw [hphase T] at hc0
      rw [hv₀] at hw ⊢
      exact hcrit T hT w hw hc0) hx unfolds
  -- the two angle differences are not optical
  have hn0 : Real.cos (r.key.nu * (ψ - φ)) ≠ Real.cos (Real.pi * r.key.nu) := by
    have h3 := sub_ne_zero.mp hden
    have h4 : r.key.nu * (ψ - φ) = η * (2 * r.key.nu * Real.arctan r.key.c₀) := by
      rcases hη with rfl | rfl
      · rw [hψe, hφe, one_mul]; ring
      · rw [hψe, hφe, neg_one_mul, Real.arctan_neg]; ring
    have h5 : Real.cos (r.key.nu * (ψ - φ)) =
        Real.cos (2 * r.key.nu * Real.arctan r.key.c₀) := by
      rw [h4]
      rcases hη with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, Real.cos_neg]
    rw [h5]
    exact h3
  have hn1 : Real.cos (r.key.nu * (ψ + φ)) ≠ Real.cos (Real.pi * r.key.nu) := by
    have hδ' := abs_lt.mp hδ
    have h3 := hreg
    rw [Key.den, Real.arctan_tan hδ'.1 hδ'.2] at h3
    have h4 : r.key.nu * (ψ + φ) = 2 * r.key.nu * δ := by rw [hψe, hφe]; ring
    rw [h4]
    exact sub_ne_zero.mp h3
  obtain ⟨ε₂, hε₂, hdensity⟩ := hc.exists_twoDensity (ν := r.key.nu) hn0 hn1
  -- the front
  have hℓ : x + x = Real.sqrt ((x * d + x * d) ^ 2 + (e y 2 - e p₀ 2) ^ 2) := by
    rw [hy.2.2, h.base.2.2]
    have h3 : (x * d + x * d) ^ 2 + (x * a - -(x * a)) ^ 2 = (x + x) ^ 2 := by
      linear_combination 4 * x ^ 2 * had
    rw [h3, Real.sqrt_sq (add_pos hx hx).le]
  obtain ⟨ε₁, hε₁, hf⟩ := front r.key.angle ⟨r.key.anglePos, r.key.angleLt⟩ ψ hψ φ hφ
    (by rwa [← Key.nu]) (by rwa [← Key.nu]) (x * d) (x * d) (mul_pos hx hd) (mul_pos hx hd)
    (e y) (e p₀) (planePart_of_parts hy.1 hy.2.1) (planePart_of_parts h.base.1 h.base.2.1)
    (x + x) hℓ
  have hcentre : (![(e y 2 - e p₀ 2) / (x + x), 0, 0] : Dir) = v₀ := by
    rw [hy.2.2, h.base.2.2, hv₀]
    have h3 : (x * a - -(x * a)) / (x + x) = a := by
      rw [div_eq_iff (add_pos hx hx).ne']
      ring
    rw [h3]
  rw [hcentre] at hf
  -- the section
  obtain ⟨ρs, hρs, hsection⟩ := h.exists_sectionData hc haT hT₀1 hs
    (by rw [add_sub_cancel]; exact hL.ne')
  -- the cutoff in the directions
  have hnear : ∀ᶠ v : Dir in 𝓝 v₀, v 0 ^ 2 + v 1 ^ 2 < T₀ ∧ v 0 ^ 2 + v 2 ^ 2 < T₀ := by
    rw [hv₀]
    refine (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa)
      |>.and ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa))
  obtain ⟨ρn, hρn, hnball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨R₀, hR₀e⟩ : ∃ z, z = min ε₁ (min ε₂ (min (ρs / 2) (min (ρc / 2) ρn))) := ⟨_, rfl⟩
  have hR₀ : 0 < R₀ := by
    rw [hR₀e]
    exact lt_min hε₁ (lt_min hε₂ (lt_min (half_pos hρs) (lt_min (half_pos hρc) hρn)))
  have hR1 : R₀ ≤ ε₁ := hR₀e ▸ min_le_left _ _
  have hR2 : R₀ ≤ ε₂ := hR₀e ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R₀ ≤ ρs := hR₀e ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hρs.le)))
  have hR4 : R₀ ≤ ρc := hR₀e ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hρc.le))))
  have hR5 : R₀ ≤ ρn := hR₀e ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨bc, hbc, -, hbcs, rb, hrb, hbc1⟩ := exists_cutoff v₀ hR₀
  have hbc1' : bc =ᶠ[𝓝 v₀] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds v₀ hrb] with w hw
    exact hbc1 w hw
  obtain ⟨hq, hqs⟩ := hdensity bc hbc (by
    rw [← hv₀]
    exact hbcs.trans (Metric.ball_subset_ball hR2))
  have hqsub : tsupport (twoDensity r.key.nu ψ φ bc) ⊆ Metric.ball v₀ R₀ := hqs.trans hbcs
  have hqK (R' : ℝ) (hR' : R₀ ≤ R') :
      tsupport (twoDensity r.key.nu ψ φ bc) ⊆ Metric.closedBall v₀ R' :=
    hqsub.trans ((Metric.ball_subset_ball hR').trans Metric.ball_subset_closedBall)
  obtain ⟨χ, J, Ψ, ζ, ε, hsd, hclosed⟩ := hsection _ hq (by rw [← hv₀]; exact hqK ρs hR3)
  obtain ⟨ρ₁, hρ₁, t₁, ht₁, hone⟩ := exists_window (x + x) hR₀
  obtain ⟨δ₁, hδ₁, hfront⟩ := hf ρ₁ (hρ₁.mono hR1) bc hbc
    (hbcs.trans (Metric.ball_subset_ball hR1)) hbc1'
  have hFront : HasFront ((WaveModel.wedge r.key.angle).modes e) (fun t => (ρ₁ t : ℂ))
      (edgeKernel (edgeDir e s ψ) (twoShift e s ψ φ) (twoDensity r.key.nu ψ φ bc)) y p₀ δ₁ := by
    have h4 := (hasFront_of_frontKernel hfront).place e
    have h5 : (fun (l : ℝ) (z : Point × Point) =>
        frontKernel (Real.pi / r.key.angle) ψ φ bc l (e z.1) (e z.2)) =
        edgeKernel (edgeDir e s ψ) (twoShift e s ψ φ) (twoDensity r.key.nu ψ φ bc) := by
      funext l z
      refine frontKernel_two e hs r.key.nu ψ φ (fun w hw => ?_) l z
      have h6 := hbcs (subset_tsupport bc hw)
      exact hnball ((Metric.mem_ball.mp h6).trans_le hR5)
    rwa [h5, AffineIsometryEquiv.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply] at h4
  -- the integral over the closed directions
  obtain ⟨δ₀, hδ₀, hlimit⟩ := exists_mirror_limit ho hden hδ hv hL hc hb hη h0 h1
    (o₀ := o 0) (ν := pullDir G (edgeDir e s ψ)) hbc (hv₀ ▸ hbc1') (χ := χ) (J := J) (Ψ := Ψ)
    hsd.radius (fun u hu => by
      have h3 := hclosed u hu
      rwa [add_sub_cancel] at h3)
  rw [← hψe, ← hφe] at hlimit
  let D : SectionLink n :=
    { first := (WaveModel.wedge r.key.angle).modes e
      firstDelay := x + x
      model := model
      place := place
      image := image
      delay := delay
      center := center
      base := p₀
      frame := o
      dir := edgeDir e s ψ
      shift := twoShift e s ψ φ
      density := twoDensity r.key.nu ψ φ bc
      turn := G
      chart := χ
      jacobian := J
      length := Ψ
      slope := ζ
      radius := ε }
  refine ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact
    { regular := regular (.wedge r.key.angle) ⟨r.key.anglePos, r.key.angleLt⟩ _
      front := ⟨ρ₁, contDiff_infty.mpr hρ₁.smooth, hρ₁.compact, ⟨t₁, ht₁, hone⟩, δ₁, hδ₁, by
        change HasFront _ _ _ (center 0) p₀ δ₁
        rw [hfirst]
        exact hFront⟩
      clear := ⟨R, hR, by
        have h3 := hclear.mono (K' := tsupport (twoDensity r.key.nu ψ φ bc)) (hqK ρc hR4) le_rfl
        have e1 : pullDir (AffineIsometryEquiv.refl ℝ Point) (edgeDir e s ψ) = edgeDir e s ψ := by
          funext w
          rfl
        have e2 : pullShift (AffineIsometryEquiv.refl ℝ Point) (edgeDir e s ψ)
            (twoShift e s ψ φ) = twoShift e s ψ φ := by
          funext p
          simp [pullShift]
        rwa [e1, e2] at h3⟩
      dir_smooth := hsmooth.1
      shift_smooth := hsmooth.2
      unit := fun w₀ hw₀ => by
        have h3 := hnball ((Metric.mem_ball.mp (hqsub hw₀)).trans_le hR5)
        have h4 : ∀ᶠ w : Dir in 𝓝 w₀, w 0 ^ 2 + w 1 ^ 2 < T₀ :=
          (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const h3.1
        filter_upwards [h4] with w hw
        change ‖e.linearIsometryEquiv.symm (rayOut s ψ w)‖ = 1
        rw [LinearIsometryEquiv.norm_map]
        exact norm_rayOut_below hs hT₀1 ψ hw
      returns := hret
      turn_eq := hmotion
      first_pos := add_pos hx hx
      delay_pos := UnfoldsTo.delay_pos unfolds
      total := total
      chart_data := hsd
      limit := ⟨δ₀, hδ₀, fun β hβ hβs hβ1 ρ hρ hρ1 γ hγ χc hχc => by
        have h4 := hlimit β hβ hβs hβ1 ρ hρ hρ1 γ hγ χc hχc
        refine (congrArg RapidDecay (funext fun k => ?_)).mpr h4
        rw [SectionLink.sectionIntegral]
        change pathSign model image * _ - _ = _
        rw [hsign, one_mul]
        rfl⟩ }

end HearingTetrahedra.Wave.RowEvaluation
