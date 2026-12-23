import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorPhysicalChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A global chart of the directions about the central two-mirror direction

The two rays leave the edge with a common component `e` along the edge and angular components
`g`, `g'`. `mirrorMatch` sends these coordinates to the differences of the developed
coordinates. This file gives a smooth map on the whole space which inverts it near the central
direction, the explicit closed directions, and the density of the change of variables.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The constants of the common-edge frame: `a² + d² = 1`, `d² = b² + c²`, `b, d > 0`. -/
structure MirrorConstants (a b c d : ℝ) : Prop where
  /-- The horizontal constant is positive. -/
  b_pos : 0 < b
  /-- The radial constant is positive. -/
  d_pos : 0 < d
  /-- The two horizontal constants. -/
  split : d ^ 2 = b ^ 2 + c ^ 2
  /-- The frame vectors are unit vectors. -/
  unit : a ^ 2 + d ^ 2 = 1

/-- The density of the chart: the inverse of the modulus of the Jacobian of `mirrorMatch`. -/
def mirrorJac (a b c d : ℝ) (v : MirrorTriple) : ℝ :=
  mirrorRad 1 v * mirrorRad 2 v /
    (mirrorQ a d 1 v * mirrorQ a d 2 v * mirrorSlope a b c d v)

/-- The closed direction with the developed vertical cosine `u`. -/
def mirrorClosed (a b c d u : ℝ) : MirrorTriple :=
  ![a * Real.sqrt (1 - u ^ 2) + c * u, -(b * u) / d, b * u / d]

/-- The directions at which the chart is used. -/
def MirrorGood (a b c d T : ℝ) (v : MirrorTriple) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T ∧ 0 < mirrorQ a d 1 v ∧
    0 < mirrorQ a d 2 v ∧ 0 < mirrorSlope a b c d v

namespace MirrorConstants

variable {a b c d T : ℝ}

/-- The central direction has radial component `d`. -/
theorem radial_center (h : MirrorConstants a b c d) (j : Fin 3) (hj : j ≠ 0) :
    mirrorRad j ![a, 0, 0] = d := by
  have h1 : (![a, 0, 0] : MirrorTriple) j = 0 := by
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  have h2 : 1 - a ^ 2 - (0 : ℝ) ^ 2 = d ^ 2 := by linear_combination -h.unit
  rw [mirrorRad, radialCosine, h1, Matrix.cons_val_zero, h2, Real.sqrt_sq h.d_pos.le]

/-- The central direction is matched to the origin. -/
theorem match_center (h : MirrorConstants a b c d) : mirrorMatch a b c d ![a, 0, 0] = 0 := by
  have h1 := h.radial_center 1 (by decide)
  have h2 := h.radial_center 2 (by decide)
  have hd := h.d_pos.ne'
  funext i
  fin_cases i <;>
    simp [mirrorMatch, mirrorH, mirrorU, mirrorComponent, h1, h2] <;>
    field_simp <;> ring

/-- The central direction is good. -/
theorem good_center (h : MirrorConstants a b c d) (hT : a ^ 2 < T) :
    MirrorGood a b c d T ![a, 0, 0] := by
  have h1 := h.radial_center 1 (by decide)
  have h2 := h.radial_center 2 (by decide)
  have hd := h.d_pos.ne'
  have hq1 : mirrorQ a d 1 ![a, 0, 0] = 1 := by
    rw [mirrorQ, h1, Matrix.cons_val_zero]
    linear_combination h.unit
  have hq2 : mirrorQ a d 2 ![a, 0, 0] = 1 := by
    rw [mirrorQ, h2, Matrix.cons_val_zero]
    linear_combination h.unit
  have hH1 : mirrorH a b c d 1 ![a, 0, 0] = 0 := by
    simp [mirrorH, mirrorComponent, h1]
    field_simp
    ring
  have hH2 : mirrorH a (-b) c d 2 ![a, 0, 0] = 0 := by
    simp [mirrorH, mirrorComponent, h2]
    field_simp
    ring
  refine ⟨by simpa using hT, by simpa using hT, by rw [hq1]; exact one_pos,
    by rw [hq2]; exact one_pos, ?_⟩
  rw [mirrorSlope, hH1, hH2, mul_zero, zero_div, zero_div, sub_zero, sub_zero, sub_neg_eq_add]
  exact add_pos h.b_pos h.b_pos

end MirrorConstants

variable {a b c d T : ℝ}

/-- The radial component is smooth where it does not vanish. -/
theorem contDiffAt_mirrorRad (j : Fin 3) {v : MirrorTriple} (hr : 0 < 1 - v 0 ^ 2 - v j ^ 2) :
    ContDiffAt ℝ ∞ (mirrorRad j) v := by
  unfold mirrorRad radialCosine
  exact ContDiffAt.sqrt (by fun_prop) hr.ne'

/-- One developed coordinate is smooth where the radial component does not vanish. -/
theorem contDiffAt_mirrorComponent (E G N : ℝ) (j : Fin 3) {v : MirrorTriple}
    (hr : 0 < 1 - v 0 ^ 2 - v j ^ 2) : ContDiffAt ℝ ∞ (mirrorComponent E G N j) v := by
  have hr' := contDiffAt_mirrorRad j hr
  unfold mirrorComponent
  exact (ContDiffAt.add (by fun_prop) (by fun_prop)).add (contDiffAt_const.mul hr')

/-- The developed longitudinal cosine is smooth. -/
theorem contDiffAt_mirrorQ (a d : ℝ) (j : Fin 3) {v : MirrorTriple}
    (hr : 0 < 1 - v 0 ^ 2 - v j ^ 2) : ContDiffAt ℝ ∞ (mirrorQ a d j) v := by
  have hr' := contDiffAt_mirrorRad j hr
  unfold mirrorQ
  exact (by fun_prop : ContDiffAt ℝ ∞ (fun v : MirrorTriple => a * v 0) v).add
    (contDiffAt_const.mul hr')

/-- The matching map is smooth where both radial components do not vanish. -/
theorem contDiffAt_mirrorMatch (a b c d : ℝ) {v : MirrorTriple}
    (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2) (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) :
    ContDiffAt ℝ ∞ (mirrorMatch a b c d) v := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (contDiffAt_mirrorComponent _ _ _ 1 h1).sub (contDiffAt_mirrorComponent _ _ _ 2 h2)
  · exact (contDiffAt_mirrorComponent _ _ _ 1 h1).sub (contDiffAt_mirrorComponent _ _ _ 2 h2)
  · exact contDiffAt_mirrorComponent _ _ _ 1 h1

/-- The slope is smooth where the longitudinal cosines do not vanish. -/
theorem contDiffAt_mirrorSlope (a b c d : ℝ) {v : MirrorTriple}
    (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2) (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2)
    (q1 : mirrorQ a d 1 v ≠ 0) (q2 : mirrorQ a d 2 v ≠ 0) :
    ContDiffAt ℝ ∞ (mirrorSlope a b c d) v := by
  have hH1 : ContDiffAt ℝ ∞ (mirrorH a b c d 1) v := contDiffAt_mirrorComponent _ _ _ 1 h1
  have hH2 : ContDiffAt ℝ ∞ (mirrorH a (-b) c d 2) v := contDiffAt_mirrorComponent _ _ _ 2 h2
  unfold mirrorSlope
  exact (contDiffAt_const.sub ((contDiffAt_const.mul hH1).div (contDiffAt_mirrorQ a d 1 h1) q1)).sub
    (contDiffAt_const.sub ((contDiffAt_const.mul hH2).div (contDiffAt_mirrorQ a d 2 h2) q2))

/-- The two radicands are positive at good directions. -/
theorem MirrorGood.rad {v : MirrorTriple} (h : MirrorGood a b c d T v) (hT : T < 1) :
    0 < 1 - v 0 ^ 2 - v 1 ^ 2 ∧ 0 < 1 - v 0 ^ 2 - v 2 ^ 2 :=
  ⟨by linarith [h.1], by linarith [h.2.1]⟩

/-- Good directions fill a neighbourhood of the central direction. -/
theorem MirrorConstants.eventually_good (h : MirrorConstants a b c d) (hT : a ^ 2 < T)
    (hT1 : T < 1) : ∀ᶠ v in 𝓝 (![a, 0, 0] : MirrorTriple), MirrorGood a b c d T v := by
  have h0 := h.good_center hT
  have hr := h0.rad hT1
  have c1 : ∀ j : Fin 3, ContinuousAt (fun v : MirrorTriple => v 0 ^ 2 + v j ^ 2) ![a, 0, 0] :=
    fun j => by fun_prop
  have cq1 := (contDiffAt_mirrorQ a d 1 hr.1).continuousAt
  have cq2 := (contDiffAt_mirrorQ a d 2 hr.2).continuousAt
  have cs := (contDiffAt_mirrorSlope a b c d hr.1 hr.2 h0.2.2.1.ne' h0.2.2.2.1.ne').continuousAt
  exact ((c1 1).eventually_lt continuousAt_const h0.1).and
    (((c1 2).eventually_lt continuousAt_const h0.2.1).and
      ((continuousAt_const.eventually_lt cq1 h0.2.2.1).and
        ((continuousAt_const.eventually_lt cq2 h0.2.2.2.1).and
          (continuousAt_const.eventually_lt cs h0.2.2.2.2))))

/-- The Jacobian of the matching map at a good direction. -/
theorem det_mirrorMatch (h : MirrorConstants a b c d) (hT1 : T < 1) {v : MirrorTriple}
    (hv : MirrorGood a b c d T v) :
    (fderiv ℝ (mirrorMatch a b c d) v).det = -(mirrorJac a b c d v)⁻¹ ∧
      0 < mirrorJac a b c d v := by
  have hr := hv.rad hT1
  have r1 : 0 < mirrorRad 1 v := Real.sqrt_pos.mpr hr.1
  have r2 : 0 < mirrorRad 2 v := Real.sqrt_pos.mpr hr.2
  obtain ⟨-, -, q1, q2, hs⟩ := hv
  refine ⟨?_, div_pos (mul_pos r1 r2) (mul_pos (mul_pos q1 q2) hs)⟩
  rw [(mirrorMatch_differential a b c d v h.d_pos.ne' h.split h.unit hr.1 hr.2 q1.ne'
    q2.ne').2, mirrorJac, inv_div]
  field_simp

/-- A smooth retraction of the whole space which is the identity near the origin and takes
every far point to a shell. -/
theorem exists_retraction {r : ℝ} (hr : 0 < r) :
    ∃ π : MirrorTriple → MirrorTriple, ContDiff ℝ ∞ π ∧
      (∀ z : MirrorTriple, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ r ^ 2 → π z = z) ∧
      (∀ z, ‖π z‖ ≤ 2 * r) ∧
      ∀ z : MirrorTriple, π z 0 ^ 2 + π z 1 ^ 2 + π z 2 ^ 2 ≤ r ^ 2 / 2 → π z = z := by
  let S : MirrorTriple → ℝ := fun z => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
  let τ : ℝ → ℝ := fun t => Real.smoothTransition ((t - r ^ 2) / r ^ 2)
  let g : ℝ → ℝ := fun t => (1 - τ t) + τ t * ((3 * r / 2) / Real.sqrt t)
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hg1 : ∀ t, t ≤ r ^ 2 → g t = 1 := fun t ht => by
    have : τ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hr2.le)
    simp only [g, this]
    ring
  have hS : ContDiff ℝ ∞ S := by
    simp only [S]
    fun_prop
  have hsm : ContDiff ℝ ∞ fun z => g (S z) • z := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : S z < r ^ 2
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hS.continuous.continuousAt.eventually (Iio_mem_nhds hz)] with y hy
      rw [hg1 _ (le_of_lt hy), one_smul, id]
    · have h0 : 0 < S z := hr2.trans_le (not_lt.mp hz)
      have hτ : ContDiffAt ℝ ∞ (fun y => τ (S y)) z :=
        Real.smoothTransition.contDiff.contDiffAt.comp z
          ((hS.contDiffAt.sub contDiffAt_const).div_const _)
      have hroot : ContDiffAt ℝ ∞ (fun y => Real.sqrt (S y)) z := hS.contDiffAt.sqrt h0.ne'
      have hg : ContDiffAt ℝ ∞ (fun y => g (S y)) z :=
        (contDiffAt_const.sub hτ).add
          (hτ.mul (contDiffAt_const.div hroot (Real.sqrt_pos.mpr h0).ne'))
      exact hg.smul contDiffAt_id
  have hSsmul : ∀ z, S (g (S z) • z) = g (S z) ^ 2 * S z := fun z => by
    simp only [S, Pi.smul_apply, smul_eq_mul]
    ring
  have hS0 : ∀ z, 0 ≤ S z := fun z => by
    simp only [S]
    positivity
  -- far points go to the shell
  have hshell : ∀ z, r ^ 2 < S z → r ^ 2 ≤ S (g (S z) • z) ∧ S (g (S z) • z) ≤ (3 * r / 2) ^ 2 := by
    intro z hz
    have h0 : 0 < S z := hr2.trans hz
    have hm : 0 < Real.sqrt (S z) := Real.sqrt_pos.mpr h0
    have hmr : r ≤ Real.sqrt (S z) := by
      rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt hz.le
    have hgm : g (S z) * Real.sqrt (S z) =
        (1 - τ (S z)) * Real.sqrt (S z) + τ (S z) * (3 * r / 2) := by
      simp only [g]
      field_simp
    have h01 : 0 ≤ τ (S z) ∧ τ (S z) ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hbound : r ≤ g (S z) * Real.sqrt (S z) ∧ g (S z) * Real.sqrt (S z) ≤ 3 * r / 2 := by
      rw [hgm]
      by_cases hbig : Real.sqrt (S z) ≤ 3 * r / 2
      · constructor
        · nlinarith [mul_nonneg h01.1 (sub_nonneg.mpr hbig)]
        · nlinarith [mul_nonneg (sub_nonneg.mpr h01.2) (sub_nonneg.mpr hbig)]
      · have h2 : 2 * r ^ 2 ≤ S z := by
          have := Real.sq_sqrt h0.le
          nlinarith [not_le.mp hbig]
        have h1 : τ (S z) = 1 := Real.smoothTransition.one_of_one_le
          ((one_le_div hr2).mpr (by linarith))
        rw [h1]
        constructor <;> linarith
    have hsq : (g (S z) * Real.sqrt (S z)) ^ 2 = S (g (S z) • z) := by
      rw [hSsmul, mul_pow, Real.sq_sqrt h0.le]
    rw [← hsq]
    exact ⟨pow_le_pow_left₀ hr.le hbound.1 2,
      pow_le_pow_left₀ (hr.le.trans hbound.1) hbound.2 2⟩
  have hsmall : ∀ z, S z ≤ r ^ 2 → g (S z) • z = z := fun z hz => by rw [hg1 _ hz, one_smul]
  refine ⟨fun z => g (S z) • z, hsm, hsmall, fun z => ?_, fun z hz => ?_⟩
  · have h4 : S (g (S z) • z) ≤ (2 * r) ^ 2 := by
      by_cases hz : S z ≤ r ^ 2
      · rw [hsmall z hz]
        nlinarith
      · exact (hshell z (not_le.mp hz)).2.trans (by nlinarith)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h5 : (g (S z) • z) i ^ 2 ≤ S (g (S z) • z) := by
      generalize g (S z) • z = y
      simp only [S]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (h5.trans h4) (by positivity)
  · change S (g (S z) • z) ≤ r ^ 2 / 2 at hz
    by_cases h : S z ≤ r ^ 2
    · exact hsmall z h
    · exact absurd ((hshell z (not_le.mp h)).1.trans hz) (by linarith)

/-- The closed direction at the centre. -/
theorem mirrorClosed_zero (a b c d : ℝ) : mirrorClosed a b c d 0 = ![a, 0, 0] := by
  simp [mirrorClosed]

/-- The closed directions depend continuously on the parameter. -/
theorem continuous_mirrorClosed (a b c d : ℝ) : Continuous (mirrorClosed a b c d) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [mirrorClosed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> fun_prop

/-- The developed coordinates of the closed directions. -/
theorem MirrorConstants.closed_data (h : MirrorConstants a b c d) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      mirrorRad 1 (mirrorClosed a b c d u) = d * Real.sqrt (1 - u ^ 2) - a * c * u / d ∧
      mirrorRad 2 (mirrorClosed a b c d u) = d * Real.sqrt (1 - u ^ 2) - a * c * u / d ∧
      mirrorQ a d 1 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
      mirrorQ a d 2 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
      mirrorSlope a b c d (mirrorClosed a b c d u) = 2 * b ∧
      mirrorMatch a b c d (mirrorClosed a b c d u) = ![0, 0, u] := by
  have hd := h.d_pos.ne'
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by
    have hc : Continuous fun u : ℝ => d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using h.d_pos)
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have hc : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [hpos, h1u] with u hu hu1
  set s := Real.sqrt (1 - u ^ 2) with hs
  have hs2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hrad : ∀ x : ℝ, x ^ 2 = (b * u / d) ^ 2 →
      Real.sqrt (1 - (a * s + c * u) ^ 2 - x ^ 2) = d * s - a * c * u / d := by
    intro x hx
    have key : 1 - (a * s + c * u) ^ 2 - x ^ 2 = (d * s - a * c * u / d) ^ 2 := by
      rw [hx]
      field_simp
      linear_combination
        (-(d ^ 2 * s ^ 2)) * h.unit + (u ^ 2 * c ^ 2 * (-1)) * h.unit +
          (u ^ 2) * h.split + (-(d ^ 2)) * hs2
    rw [key, Real.sqrt_sq hu.le]
  have r1 : mirrorRad 1 (mirrorClosed a b c d u) = d * s - a * c * u / d := by
    have := hrad (-(b * u) / d) (by ring)
    simpa [mirrorRad, radialCosine, mirrorClosed, ← hs] using this
  have r2 : mirrorRad 2 (mirrorClosed a b c d u) = d * s - a * c * u / d := by
    have := hrad (b * u / d) rfl
    simpa [mirrorRad, radialCosine, mirrorClosed, ← hs] using this
  have q : ∀ j : Fin 3, mirrorRad j (mirrorClosed a b c d u) = d * s - a * c * u / d →
      mirrorQ a d j (mirrorClosed a b c d u) = s := by
    intro j hj
    rw [mirrorQ, hj]
    simp only [mirrorClosed, ← hs, Matrix.cons_val_zero]
    field_simp
    linear_combination s * h.unit
  have e0 : mirrorClosed a b c d u 0 = a * s + c * u := rfl
  have e1 : mirrorClosed a b c d u 1 = -(b * u) / d := rfl
  have e2 : mirrorClosed a b c d u 2 = b * u / d := rfl
  have H1 : mirrorH a b c d 1 (mirrorClosed a b c d u) = 0 := by
    rw [mirrorH, mirrorComponent, r1, e0, e1]
    field_simp
    linear_combination (b * c * u) * h.unit
  have H2 : mirrorH a (-b) c d 2 (mirrorClosed a b c d u) = 0 := by
    rw [mirrorH, mirrorComponent, r2, e0, e2]
    field_simp
    linear_combination (-(b * c * u)) * h.unit
  have U1 : mirrorU a b c d 1 (mirrorClosed a b c d u) = u := by
    rw [mirrorU, mirrorComponent, r1, e0, e1]
    field_simp
    linear_combination (c ^ 2 * u) * h.unit - u * h.split
  have U2 : mirrorU a (-b) c d 2 (mirrorClosed a b c d u) = u := by
    rw [mirrorU, mirrorComponent, r2, e0, e2]
    field_simp
    linear_combination (c ^ 2 * u) * h.unit - u * h.split
  refine ⟨r1, r2, q 1 r1, q 2 r2, ?_, ?_⟩
  · rw [mirrorSlope, H1, H2, mul_zero, zero_div, zero_div]
    ring
  · rw [mirrorMatch, H1, H2, U1, U2, sub_zero, sub_self]

/-- A smooth global map of the whole space which inverts `mirrorMatch` near the central
direction, has only good directions as values, and reaches a small ball of directions only from
matched points. -/
theorem MirrorConstants.exists_inverse (h : MirrorConstants a b c d) (hT : a ^ 2 < T)
    (hT1 : T < 1) :
    ∃ inv : MirrorTriple → MirrorTriple, ∃ ρ : ℝ, 0 < ρ ∧ ContDiff ℝ ∞ inv ∧
      (∀ z, MirrorGood a b c d T (inv z)) ∧
      (∀ v ∈ Metric.closedBall (![a, 0, 0] : MirrorTriple) ρ,
        inv (mirrorMatch a b c d v) = v ∧ MirrorGood a b c d T v) ∧
      (∀ z, inv z ∈ Metric.closedBall (![a, 0, 0] : MirrorTriple) ρ →
        mirrorMatch a b c d (inv z) = z) ∧
      InjOn (mirrorMatch a b c d) (Metric.closedBall (![a, 0, 0] : MirrorTriple) ρ) ∧
      ∀ v ∈ Metric.closedBall (![a, 0, 0] : MirrorTriple) ρ,
        ∀ᶠ z in 𝓝 (mirrorMatch a b c d v), mirrorMatch a b c d (inv z) = z := by
  let v₀ : MirrorTriple := ![a, 0, 0]
  let F := mirrorMatch a b c d
  have h0 := h.good_center hT
  have hsm : ∀ v, MirrorGood a b c d T v → ContDiffAt ℝ ∞ F v := fun v hv =>
    contDiffAt_mirrorMatch a b c d (hv.rad hT1).1 (hv.rad hT1).2
  have hdet : ∀ v, MirrorGood a b c d T v → (fderiv ℝ F v).toLinearMap.det ≠ 0 := by
    intro v hv
    have h1 := det_mirrorMatch h hT1 hv
    change (fderiv ℝ (mirrorMatch a b c d) v).det ≠ 0
    rw [h1.1]
    exact neg_ne_zero.mpr (inv_ne_zero h1.2.ne')
  have hE : ∀ v, MirrorGood a b c d T v → ∃ E : MirrorTriple ≃L[ℝ] MirrorTriple,
      HasFDerivAt F (E : MirrorTriple →L[ℝ] MirrorTriple) v := by
    intro v hv
    refine ⟨((fderiv ℝ F v).toLinearMap.equivOfDetNeZero (hdet v hv)).toContinuousLinearEquiv, ?_⟩
    have h1 : ((((fderiv ℝ F v).toLinearMap.equivOfDetNeZero
        (hdet v hv)).toContinuousLinearEquiv) : MirrorTriple →L[ℝ] MirrorTriple) =
        fderiv ℝ F v := by
      ext w i
      rfl
    rw [h1]
    exact ((hsm v hv).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨E₀, hE₀⟩ := hE v₀ h0
  have hstrict : HasStrictFDerivAt F (E₀ : MirrorTriple →L[ℝ] MirrorTriple) v₀ :=
    (hsm v₀ h0).hasStrictFDerivAt' hE₀ (by simp)
  let P := hstrict.toOpenPartialHomeomorph F
  have hP : ⇑P = F := hstrict.toOpenPartialHomeomorph_coe
  have hv₀ : v₀ ∈ P.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((h.eventually_good hT hT1).and (P.open_source.mem_nhds hv₀))
  have hF0 : F v₀ = 0 := h.match_center
  have himg : IsOpen (P '' Metric.ball v₀ ρ₁) :=
    P.isOpen_image_of_subset_source Metric.isOpen_ball fun v hv => (hball v hv).2
  have h0img : (0 : MirrorTriple) ∈ P '' Metric.ball v₀ ρ₁ :=
    ⟨v₀, Metric.mem_ball_self hρ₁, by rw [hP, hF0]⟩
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.mp himg 0 h0img
  have hr : 0 < η / 4 := by positivity
  obtain ⟨π, hπs, hπid, hπb, hπfar⟩ := exists_retraction hr
  have hpre : ∀ z, P.symm (π z) ∈ Metric.ball v₀ ρ₁ ∧ π z ∈ P.target ∧
      F (P.symm (π z)) = π z := by
    intro z
    have h1 : π z ∈ Metric.ball (0 : MirrorTriple) η := by
      rw [mem_ball_zero_iff]
      exact (hπb z).trans_lt (by linarith)
    obtain ⟨v, hv, h2⟩ := hsub h1
    have hvs := (hball v hv).2
    have h3 : π z ∈ P.target := h2 ▸ P.map_source hvs
    refine ⟨?_, h3, ?_⟩
    · rw [← h2, P.left_inv hvs]
      exact hv
    · rw [← hP]
      exact P.right_inv h3
  have hinv : ContDiff ℝ ∞ fun z => P.symm (π z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨h1, h2, -⟩ := hpre z
    have hg := (hball _ h1).1
    obtain ⟨E, hE'⟩ := hE _ hg
    have h3 : ContDiffAt ℝ ∞ P.symm (π z) :=
      P.contDiffAt_symm h2 (f₀' := E) (by rw [hP]; exact hE') (by rw [hP]; exact hsm _ hg)
    exact h3.comp z hπs.contDiffAt
  have hsmall : ∀ᶠ v in 𝓝 v₀, F v 0 ^ 2 + F v 1 ^ 2 + F v 2 ^ 2 < (η / 4) ^ 2 / 2 := by
    have hc : ContinuousAt (fun v => F v 0 ^ 2 + F v 1 ^ 2 + F v 2 ^ 2) v₀ := by
      have h1 : ∀ i : Fin 3, ContinuousAt (fun v => F v i) v₀ := fun i =>
        (continuous_apply i).continuousAt.comp (hsm v₀ h0).continuousAt
      exact (((h1 0).pow 2).add ((h1 1).pow 2)).add ((h1 2).pow 2)
    refine hc.eventually_lt continuousAt_const ?_
    rw [hF0]
    have h2 : (0 : ℝ) < (η / 4) ^ 2 / 2 := by positivity
    simpa using h2
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp
    (hsmall.and (Metric.ball_mem_nhds v₀ hρ₁))
  have hsub₂ : ∀ v ∈ Metric.closedBall v₀ (ρ₂ / 2),
      (F v 0 ^ 2 + F v 1 ^ 2 + F v 2 ^ 2 < (η / 4) ^ 2 / 2) ∧ v ∈ Metric.ball v₀ ρ₁ :=
    fun v hv => hball₂ v (Metric.closedBall_subset_ball (by linarith) hv)
  have hleft : ∀ v ∈ Metric.closedBall v₀ (ρ₂ / 2), P.symm (π (F v)) = v := by
    intro v hv
    obtain ⟨h1, h2⟩ := hsub₂ v hv
    rw [hπid (F v) (by nlinarith), ← hP]
    exact P.left_inv (hball v h2).2
  refine ⟨fun z => P.symm (π z), ρ₂ / 2, by positivity, hinv, fun z => (hball _ (hpre z).1).1,
    fun v hv => ⟨hleft v hv, (hball v (hsub₂ v hv).2).1⟩, fun z hz => ?_, ?_, ?_⟩
  · have h1 := (hsub₂ _ hz).1
    rw [(hpre z).2.2] at h1
    exact (hpre z).2.2.trans (hπfar z h1.le)
  swap
  · intro v hv
    have h1 := (hsub₂ v hv).1
    have h2 : ∀ᶠ z in 𝓝 (F v), z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < (η / 4) ^ 2 := by
      have hc : Continuous fun z : MirrorTriple => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (h1.trans (by
        have : (0 : ℝ) < (η / 4) ^ 2 := by positivity
        linarith))
    filter_upwards [h2] with z hz
    have h3 := (hpre z).2.2
    rw [hπid z hz.le] at h3 ⊢
    exact h3
  · intro v hv w hw hvw
    change F v = F w at hvw
    rw [← hleft v hv, ← hleft w hw, hvw]

end HearingTetrahedra.Wave.RowEvaluation
