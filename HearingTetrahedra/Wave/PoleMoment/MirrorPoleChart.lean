import HearingTetrahedra.Wave.PoleMoment.PlaneChart

/-!
# The two-mirror directions with the coordinate across the pole

Two-mirror rows with an optical centre. The transverse frequency of a directed two-mirror orbit
and the difference `v 1 - v 2` of the angular components are coordinates of the directions near
the central one. The closed direction with the developed vertical cosine `u` has the last
coordinate `-2 b u / d`.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.PoleMoment

variable {a b c d T : ℝ}

/-- The transverse frequency and the difference of the angular components. -/
def mirrorCross (a b c d : ℝ) (v : MirrorTriple) : MirrorTriple :=
  ![mirrorMatch a b c d v 0, mirrorMatch a b c d v 1, v 1 - v 2]

/-- The derivative of the horizontal difference along the edge. -/
def crossAlong (a b d : ℝ) (v : MirrorTriple) : ℝ :=
  2 * b + a * b / d * (v 0 / mirrorRad 1 v + v 0 / mirrorRad 2 v)

/-- The derivative of the vertical difference in the common angular direction. -/
def crossAngular (a b c d : ℝ) (v : MirrorTriple) : ℝ :=
  2 * b / d + a * c / d * (v 2 / mirrorRad 2 v - v 1 / mirrorRad 1 v)

/-- The Jacobian of `mirrorCross`. -/
def crossDet (a b c d : ℝ) (v : MirrorTriple) : ℝ :=
  crossAlong a b d v * crossAngular a b c d v +
    a * c / d * (v 0 / mirrorRad 1 v - v 0 / mirrorRad 2 v) *
      (a * b / d * (v 1 / mirrorRad 1 v + v 2 / mirrorRad 2 v))

/-- The derivative of one developed coordinate. -/
private theorem component_diff (E G N : ℝ) (j : Fin 3) (v : MirrorTriple)
    (hr : 0 < 1 - v 0 ^ 2 - v j ^ 2) :
    ∃ A : MirrorTriple →L[ℝ] ℝ, HasFDerivAt (mirrorComponent E G N j) A v ∧
      ∀ t, A t = (E - N * v 0 / mirrorRad j v) * t 0 + (G - N * v j / mirrorRad j v) * t j := by
  have he := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) v
  have hg := hasFDerivAt_apply (𝕜 := ℝ) j v
  have hs := ((he.mul he).const_sub (1 : ℝ)).sub (hg.mul hg)
  have hpos : (1 - v 0 * v 0 - v j * v j) ≠ 0 := by simpa only [pow_two] using hr.ne'
  have hd := hs.sqrt hpos
  have h := ((he.const_mul E).add (hg.const_mul G)).add (hd.const_mul N)
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [mirrorComponent, mirrorRad, radialCosine, pow_two]), ?_⟩
  intro t
  have hroot := (Real.sqrt_pos.mpr hr).ne'
  simp [mirrorRad, radialCosine, smul_eq_mul, ← pow_two]
  field_simp [hroot]
  ring

/-- The Jacobian of the coordinates. -/
theorem det_mirrorCross (a b c d : ℝ) {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) :
    (fderiv ℝ (mirrorCross a b c d) v).det = crossDet a b c d v := by
  obtain ⟨H, hH, eH⟩ := component_diff b (c / d) (-a * b / d) 1 v h1
  obtain ⟨H', hH', eH'⟩ := component_diff (-b) (c / d) (-a * (-b) / d) 2 v h2
  obtain ⟨U, hU, eU⟩ := component_diff c (-b / d) (-a * c / d) 1 v h1
  obtain ⟨U', hU', eU'⟩ := component_diff c (-(-b) / d) (-a * c / d) 2 v h2
  let P (j : Fin 3) : MirrorTriple →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let J : MirrorTriple →L[ℝ] MirrorTriple :=
    ContinuousLinearMap.pi ![H - H', U - U', P 1 - P 2]
  have hJ : HasFDerivAt (mirrorCross a b c d) J v := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · exact hH.sub hH'
    · exact hU.sub hU'
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) v).sub
        (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) v)
  rw [hJ.fderiv]
  let A (s : ℝ) (j : Fin 3) := s - (-a * s / d) * v 0 / mirrorRad j v
  let B (s : ℝ) (j : Fin 3) := c / d - (-a * s / d) * v j / mirrorRad j v
  let C (j : Fin 3) := c - (-a * c / d) * v 0 / mirrorRad j v
  let D (s : ℝ) (j : Fin 3) := -s / d - (-a * c / d) * v j / mirrorRad j v
  have hmat : LinearMap.toMatrix' J.toLinearMap =
      !![A b 1 - A (-b) 2, B b 1, -B (-b) 2; C 1 - C 2, D b 1, -D (-b) 2; 0, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, J, P, eH, eU, eH', eU', A, B, C, D]
  change J.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val, A, B, C, D, crossDet, crossAlong, crossAngular]
  ring

/-- The directions at which the coordinates are used. -/
def CrossGood (a b c d T : ℝ) (v : MirrorTriple) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T ∧ 0 < crossDet a b c d v

/-- The two radicands are positive at good directions. -/
theorem CrossGood.rad {v : MirrorTriple} (h : CrossGood a b c d T v) (hT : T < 1) :
    0 < 1 - v 0 ^ 2 - v 1 ^ 2 ∧ 0 < 1 - v 0 ^ 2 - v 2 ^ 2 :=
  ⟨by linarith [h.1], by linarith [h.2.1]⟩

/-- The Jacobian is smooth where the radial components do not vanish. -/
theorem contDiffAt_crossDet (a b c d : ℝ) {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) : ContDiffAt ℝ ∞ (crossDet a b c d) v := by
  have r1 := contDiffAt_mirrorRad 1 h1
  have r2 := contDiffAt_mirrorRad 2 h2
  have n1 : mirrorRad 1 v ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have n2 : mirrorRad 2 v ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have p (j : Fin 3) : ContDiffAt ℝ ∞ (fun v : MirrorTriple => v j) v :=
    (contDiff_apply ℝ ℝ j).contDiffAt
  have q01 := (p 0).div r1 n1
  have q02 := (p 0).div r2 n2
  have q1 := (p 1).div r1 n1
  have q2 := (p 2).div r2 n2
  unfold crossDet crossAlong crossAngular
  exact ((contDiffAt_const.add (contDiffAt_const.mul (q01.add q02))).mul
    (contDiffAt_const.add (contDiffAt_const.mul (q2.sub q1)))).add
      ((contDiffAt_const.mul (q01.sub q02)).mul (contDiffAt_const.mul (q1.add q2)))

/-- The coordinates are smooth where the radial components do not vanish. -/
theorem contDiffAt_mirrorCross (a b c d : ℝ) {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) : ContDiffAt ℝ ∞ (mirrorCross a b c d) v := by
  have h3 := contDiffAt_pi.mp (contDiffAt_mirrorMatch a b c d h1 h2)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h3 0
  · exact h3 1
  · exact ((contDiff_apply ℝ ℝ (1 : Fin 3)).sub (contDiff_apply ℝ ℝ (2 : Fin 3))).contDiffAt

/-- The central direction is sent to the origin. -/
theorem mirrorCross_center (h : MirrorConstants a b c d) : mirrorCross a b c d ![a, 0, 0] = 0 := by
  have h1 := h.match_center
  funext i
  fin_cases i
  · exact congrFun h1 0
  · exact congrFun h1 1
  · simp [mirrorCross]

/-- Good directions fill a neighbourhood of the central direction. -/
theorem eventually_crossGood (h : MirrorConstants a b c d) (hT : a ^ 2 < T) (hT1 : T < 1) :
    ∀ᶠ v in 𝓝 (![a, 0, 0] : MirrorTriple), CrossGood a b c d T v := by
  have hb := h.b_pos
  have hd := h.d_pos
  have hr := (h.good_center hT).rad hT1
  have c1 : ∀ j : Fin 3, ContinuousAt (fun v : MirrorTriple => v 0 ^ 2 + v j ^ 2) ![a, 0, 0] :=
    fun j => by fun_prop
  have h0 : 0 < crossDet a b c d ![a, 0, 0] := by
    have h2 : crossDet a b c d ![a, 0, 0] =
        (2 * b + a * b / d * (a / d + a / d)) * (2 * b / d) := by
      simp [crossDet, crossAlong, crossAngular, h.radial_center 1 (by decide),
        h.radial_center 2 (by decide)]
    have h3 : a * b / d * (a / d + a / d) = 2 * b * (a / d) ^ 2 := by ring
    rw [h2, h3]
    positivity
  exact ((c1 1).eventually_lt continuousAt_const (by simpa using hT)).and
    (((c1 2).eventually_lt continuousAt_const (by simpa using hT)).and
      (continuousAt_const.eventually_lt (contDiffAt_crossDet a b c d hr.1 hr.2).continuousAt h0))

/-- The coordinates and the Jacobian at the closed directions. -/
theorem crossClosed_data (h : MirrorConstants a b c d) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      mirrorCross a b c d (mirrorClosed a b c d u) = ![0, 0, -(2 * b * u / d)] ∧
      (crossDet a b c d (mirrorClosed a b c d u))⁻¹ =
        d * (d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 / (4 * b ^ 2 * (1 - u ^ 2)) := by
  have hd := h.d_pos.ne'
  have hb := h.b_pos.ne'
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by
    have hc : Continuous fun u : ℝ => d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using h.d_pos)
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have hc : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [h.closed_data, hpos, h1u] with u hcl hR hu
  obtain ⟨r1, r2, -, -, -, hm⟩ := hcl
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have e0 : mirrorClosed a b c d u 0 = a * Real.sqrt (1 - u ^ 2) + c * u := rfl
  have e1 : mirrorClosed a b c d u 1 = -(b * u) / d := rfl
  have e2 : mirrorClosed a b c d u 2 = b * u / d := rfl
  constructor
  · funext i
    fin_cases i
    · exact congrFun hm 0
    · exact congrFun hm 1
    · change mirrorClosed a b c d u 1 - mirrorClosed a b c d u 2 = -(2 * b * u / d)
      rw [e1, e2]
      ring
  · rw [show 4 * b ^ 2 * (1 - u ^ 2) = 4 * b ^ 2 * Real.sqrt (1 - u ^ 2) ^ 2 by rw [hs2]]
    generalize Real.sqrt (1 - u ^ 2) = s at r1 r2 hR hs e0 ⊢
    have hR' : d ^ 2 * s = d * (d * s - a * c * u / d) + a * c * u := by
      field_simp
      ring
    generalize d * s - a * c * u / d = R at r1 r2 hR hR' ⊢
    have h3 : d * R + a * (a * s + c * u) = s := by linear_combination s * h.unit - hR'
    have h4 : crossDet a b c d (mirrorClosed a b c d u) = 4 * b ^ 2 * s ^ 2 / (d * R ^ 2) := by
      have h5 : crossAlong a b d (mirrorClosed a b c d u) = 2 * b * s / (d * R) := by
        rw [crossAlong, r1, r2, e0, eq_div_iff (mul_ne_zero hd hR.ne')]
        field_simp
        linear_combination 2 * h3
      have h6 : crossAngular a b c d (mirrorClosed a b c d u) = 2 * b * s / R := by
        rw [crossAngular, r1, r2, e1, e2, eq_div_iff hR.ne']
        field_simp
        linear_combination (-2) * hR'
      rw [crossDet, h5, h6, r1, r2, sub_self, mul_zero, zero_mul, add_zero]
      field_simp
      ring
    rw [h4, inv_div]

end HearingTetrahedra.Wave.PoleMoment
