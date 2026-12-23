import HearingTetrahedra.Wave.PeriodicTrace.GapExchange
import HearingTetrahedra.Wave.ReflectionGroup
import HearingTetrahedra.Wave.WedgeFront.BesselSeries

/-!
# The local models of the wave group of a tetrahedron

Near a point of a periodic ray the tetrahedron is one of four models: free space, a wedge of
opening `π / n` (a half-space for `n = 1`), a wedge of any opening below `π`, or such a wedge
cut by a face orthogonal to its edge. Each model is given by its Dirichlet modes in standard
coordinates: plane waves, signed sums of plane waves over the dihedral group, and products of
Bessel, sine and exponential functions.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- The projection of a point to the plane orthogonal to the edge. -/
def planePart (x : Point) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

/-- The open wedge of opening `β` about the third axis. -/
def wedgeSet (β : ℝ) : Set Point := {x | Complex.arg (planePart x) ∈ Ioo 0 β}

/-- The wedge of opening `β` above the plane orthogonal to its edge. -/
def edgeProductSet (β : ℝ) : Set Point := wedgeSet β ∩ {x | 0 < x 2}

/-- The local models. -/
inductive WaveModel
  /-- Free space. -/
  | free
  /-- The wedge of opening `π / (n + 1)`, treated by images. -/
  | image (n : ℕ)
  /-- The wedge of opening `β`. -/
  | wedge (β : ℝ)
  /-- The wedge of opening `β` cut by the plane orthogonal to its edge. -/
  | edgeProduct (β : ℝ)

namespace WaveModel

/-- The openings of general wedges lie strictly between `0` and `π`. -/
def Valid : WaveModel → Prop
  | free => True
  | image _ => True
  | wedge β => β ∈ Ioo 0 Real.pi
  | edgeProduct β => β ∈ Ioo 0 Real.pi

/-- The domain in standard coordinates. -/
def domain : WaveModel → Set Point
  | free => univ
  | image n => wedgeSet (Real.pi / ((n + 1 : ℕ) : ℝ))
  | wedge β => wedgeSet β
  | edgeProduct β => edgeProductSet β

/-- The domain after a placement by an isometry. -/
def placedDomain (M : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point) : Set Point := e ⁻¹' M.domain

end WaveModel

/-- The plane wave with frequency vector `ξ` at the image of `x` under a plane isometry. -/
def imageWave (r : ℂ ≃ₗᵢ[ℝ] ℂ) (ξ x : Point) : ℂ :=
  Complex.exp (Complex.I * ((ξ 0 * (r (planePart x)).re + ξ 1 * (r (planePart x)).im +
    ξ 2 * x 2 : ℝ) : ℂ))

/-- The normalized plane waves of free space. -/
def freeMode (a : ModeIndex) (x : Point) : ℂ :=
  (((Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) * imageWave (LinearIsometryEquiv.refl ℝ ℂ) a.1 x

/-- The normalized signed sums of plane waves over the dihedral group. -/
def imageMode (n : ℕ) (a : ModeIndex) : Point → ℂ :=
  (wedgeSet (Real.pi / ((n + 1 : ℕ) : ℝ))).indicator fun x =>
    ((Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
      ∑ g : DihedralGroup (n + 1), (((dihedralSign (n + 1) g : ℤˣ) : ℤ) : ℂ) *
        imageWave (DihedralPlane.action (n + 1) g) a.1 x

/-- The angular and radial factor of a wedge mode: radial frequency `|ξ₀|`, angular
order `(j + 1) π / β`. -/
def wedgeFactor (β : ℝ) (a : ModeIndex) (x : Point) : ℝ :=
  Real.sqrt (2 / β) * besselJ ((a.2 + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖) *
    Real.sin ((a.2 + 1) * (Real.pi / β) * Complex.arg (planePart x))

/-- The normalized modes of a wedge. -/
def wedgeMode (β : ℝ) (a : ModeIndex) : Point → ℂ :=
  (wedgeSet β).indicator fun x => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (wedgeFactor β a x : ℂ) *
    Complex.exp (Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ))

/-- The normalized modes of a wedge cut by the plane orthogonal to its edge. -/
def edgeProductMode (β : ℝ) (a : ModeIndex) : Point → ℂ :=
  (edgeProductSet β).indicator fun x =>
    ((Real.sqrt (2 / Real.pi) * wedgeFactor β a x * Real.sin (a.1 1 * x 2) : ℝ) : ℂ)

/-- The spectral measure of plane waves: Lebesgue measure on frequency vectors. -/
def planeMeasure : Measure ModeIndex := (volume : Measure Point).prod (Measure.dirac 0)

/-- The radial spectral measure `ρ dρ dζ` on a set of frequencies, with the counting
measure on angular orders. The third frequency coordinate is a dummy variable of mass one. -/
def radialMeasure (S : Set Point) : Measure ModeIndex :=
  ((volume.restrict (S ∩ {ξ | 0 < ξ 0 ∧ ξ 2 ∈ Icc 0 1})).withDensity
    fun ξ => ENNReal.ofReal (ξ 0)).prod Measure.count

private theorem continuous_planePart : Continuous planePart := by
  unfold planePart
  fun_prop

private theorem measurable_arg : Measurable fun x : Point => Complex.arg (planePart x) :=
  Complex.measurable_arg.comp continuous_planePart.measurable

/-- Wedges are measurable. -/
theorem measurableSet_wedgeSet (β : ℝ) : MeasurableSet (wedgeSet β) :=
  measurable_arg measurableSet_Ioo

/-- Wedges cut by a plane are measurable. -/
theorem measurableSet_edgeProductSet (β : ℝ) : MeasurableSet (edgeProductSet β) :=
  (measurableSet_wedgeSet β).inter
    (measurableSet_lt measurable_const (by fun_prop : Continuous fun x : Point => x 2).measurable)

private theorem continuous_imageWave (r : ℂ ≃ₗᵢ[ℝ] ℂ) :
    Continuous fun q : ModeIndex × Point => imageWave r q.1.1 q.2 := by
  have h : Continuous fun q : ModeIndex × Point => r (planePart q.2) :=
    r.continuous.comp (continuous_planePart.comp continuous_snd)
  have h1 := Complex.continuous_re.comp h
  have h2 := Complex.continuous_im.comp h
  unfold imageWave
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact ((Continuous.mul (by fun_prop) h1).add (Continuous.mul (by fun_prop) h2)).add
    (by fun_prop)

private theorem measurable_bessel {ν : ℝ} (hν : 0 ≤ ν) :
    Measurable fun z : ℝ => besselJ ν |z| := by
  apply measurable_of_tendsto_metrizable (f := fun N (z : ℝ) =>
    ∑ k ∈ Finset.range N, besselTerm ν |z| k)
  · intro N
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    unfold besselTerm modifiedBesselTerm
    fun_prop
  · exact tendsto_pi_nhds.mpr fun z =>
      (summable_besselTerm hν (abs_nonneg z)).hasSum.tendsto_sum_nat

private theorem measurable_wedgeFactor {β : ℝ} (hβ : 0 ≤ β) :
    Measurable (Function.uncurry (wedgeFactor β)) := by
  have h : Measurable fun q : ℕ × (Point × Point) =>
      Real.sqrt (2 / β) * besselJ ((q.1 + 1) * (Real.pi / β)) |q.2.1 0 * ‖planePart q.2.2‖| *
        Real.sin ((q.1 + 1) * (Real.pi / β) * Complex.arg (planePart q.2.2)) := by
    refine measurable_from_prod_countable_right fun n => ?_
    have h1 : Measurable fun q : Point × Point => q.1 0 * ‖planePart q.2‖ :=
      ((by fun_prop : Continuous fun q : Point × Point => q.1 0).mul
        (continuous_planePart.comp continuous_snd).norm).measurable
    have h2 := (measurable_bessel (ν := (n + 1) * (Real.pi / β)) (by positivity)).comp h1
    have h4 : Measurable fun q : Point × Point =>
        Real.sin ((n + 1) * (Real.pi / β) * Complex.arg (planePart q.2)) :=
      Real.measurable_sin.comp ((measurable_arg.comp measurable_snd).const_mul _)
    exact (h2.const_mul (Real.sqrt (2 / β))).mul h4
  have hf : Measurable fun q : ModeIndex × Point => (q.1.2, (q.1.1, q.2)) := by fun_prop
  have h3 : Function.uncurry (wedgeFactor β) = (fun q : ℕ × (Point × Point) =>
      Real.sqrt (2 / β) * besselJ ((q.1 + 1) * (Real.pi / β)) |q.2.1 0 * ‖planePart q.2.2‖| *
        Real.sin ((q.1 + 1) * (Real.pi / β) * Complex.arg (planePart q.2.2))) ∘
      fun q : ModeIndex × Point => (q.1.2, (q.1.1, q.2)) := by
    funext q
    simp only [Function.comp, Function.uncurry, wedgeFactor, abs_mul, abs_norm]
  rw [h3]
  exact h.comp hf

/-- The Euclidean frequency of the plane waves. -/
def planeFrequency (a : ModeIndex) : ℝ := ‖a.1‖

/-- The frequency of a mode with radial and axial frequencies. -/
def axialFrequency (a : ModeIndex) : ℝ := Real.sqrt (a.1 0 ^ 2 + a.1 1 ^ 2)

private theorem measurable_axialFrequency : Measurable axialFrequency := by
  unfold axialFrequency
  exact (by fun_prop : Continuous fun a : ModeIndex =>
    Real.sqrt (a.1 0 ^ 2 + a.1 1 ^ 2)).measurable

private theorem radial_sigmaFinite (S : Set Point) : SigmaFinite (radialMeasure S) := by
  unfold radialMeasure
  infer_instance

/-- Extension of a mode family by a zero family when the opening is not positive. -/
private theorem measurable_wedgeMode (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (Function.uncurry (wedgeMode β)) := by
  have h : Function.uncurry (wedgeMode β) = (univ ×ˢ wedgeSet β).indicator
      fun q : ModeIndex × Point => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ((Function.uncurry (wedgeFactor β) q : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((q.1.1 1 * q.2 2 : ℝ) : ℂ)) := by
    funext q
    rw [indicator_univ_prod]
    rfl
  rw [h]
  refine Measurable.indicator ?_ (MeasurableSet.univ.prod (measurableSet_wedgeSet β))
  exact (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_wedgeFactor hβ))).mul
    (by fun_prop : Continuous fun q : ModeIndex × Point =>
      Complex.exp (Complex.I * ((q.1.1 1 * q.2 2 : ℝ) : ℂ))).measurable

private theorem measurable_edgeProductMode (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (Function.uncurry (edgeProductMode β)) := by
  have h : Function.uncurry (edgeProductMode β) = (univ ×ˢ edgeProductSet β).indicator
      fun q : ModeIndex × Point => ((Real.sqrt (2 / Real.pi) *
        Function.uncurry (wedgeFactor β) q * Real.sin (q.1.1 1 * q.2 2) : ℝ) : ℂ) := by
    funext q
    rw [indicator_univ_prod]
    rfl
  rw [h]
  refine Measurable.indicator ?_ (MeasurableSet.univ.prod (measurableSet_edgeProductSet β))
  exact Complex.measurable_ofReal.comp ((measurable_const.mul (measurable_wedgeFactor hβ)).mul
    (by fun_prop : Continuous fun q : ModeIndex × Point => Real.sin (q.1.1 1 * q.2 2)).measurable)

private theorem measurable_imageMode (n : ℕ) : Measurable (Function.uncurry (imageMode n)) := by
  have h : Function.uncurry (imageMode n) =
      (univ ×ˢ wedgeSet (Real.pi / ((n + 1 : ℕ) : ℝ))).indicator
        fun q : ModeIndex × Point =>
          ((Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
            ∑ g : DihedralGroup (n + 1), (((dihedralSign (n + 1) g : ℤˣ) : ℤ) : ℂ) *
              imageWave (DihedralPlane.action (n + 1) g) q.1.1 q.2 := by
    funext q
    rw [indicator_univ_prod]
    rfl
  rw [h]
  refine Measurable.indicator ?_ (MeasurableSet.univ.prod (measurableSet_wedgeSet _))
  exact (continuous_const.mul (continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_imageWave _))).measurable

namespace WaveModel

/-- The mode functions in standard coordinates; a negative opening is read as zero. -/
def baseMode : WaveModel → ModeIndex → Point → ℂ
  | free => freeMode
  | image n => imageMode n
  | wedge β => wedgeMode (max β 0)
  | edgeProduct β => edgeProductMode (max β 0)

/-- The spectral measure. -/
def baseMeasure : WaveModel → Measure ModeIndex
  | free => planeMeasure
  | image _ => planeMeasure
  | wedge _ => radialMeasure univ
  | edgeProduct _ => radialMeasure {ξ | 0 < ξ 1}

/-- The frequencies. -/
def baseFrequency : WaveModel → ModeIndex → ℝ
  | free => planeFrequency
  | image _ => planeFrequency
  | wedge _ => axialFrequency
  | edgeProduct _ => axialFrequency

/-- The Dirichlet modes of a model placed by an isometry. -/
def modes (M : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point) : GapModes where
  measure := M.baseMeasure
  sigmaFinite := by
    cases M with
    | free => exact inferInstanceAs (SigmaFinite ((volume : Measure Point).prod _))
    | image n => exact inferInstanceAs (SigmaFinite ((volume : Measure Point).prod _))
    | wedge β => exact radial_sigmaFinite _
    | edgeProduct β => exact radial_sigmaFinite _
  mode a x := M.baseMode a (e x)
  frequency := M.baseFrequency
  measurable_mode := by
    have h : Measurable (Function.uncurry M.baseMode) := by
      cases M with
      | free => exact (continuous_const.mul (continuous_imageWave _)).measurable
      | image n => exact measurable_imageMode n
      | wedge β => exact measurable_wedgeMode _ (le_max_right _ _)
      | edgeProduct β => exact measurable_edgeProductMode _ (le_max_right _ _)
    exact h.comp (measurable_fst.prodMk (e.continuous.measurable.comp measurable_snd))
  measurable_frequency := by
    cases M with
    | free => exact (continuous_norm.comp continuous_fst).measurable
    | image n => exact (continuous_norm.comp continuous_fst).measurable
    | wedge β => exact measurable_axialFrequency
    | edgeProduct β => exact measurable_axialFrequency
  frequency_nonneg a := by
    cases M with
    | free => exact norm_nonneg _
    | image n => exact norm_nonneg _
    | wedge β => exact Real.sqrt_nonneg _
    | edgeProduct β => exact Real.sqrt_nonneg _

end WaveModel

/-- The modes of every model are locally square integrable, have a locally finite trace
of the third power of the resolvent, and satisfy Bessel's inequality. -/
def ModelsRegular : Prop :=
  ∀ M : WaveModel, M.Valid → ∀ e : Point ≃ᵃⁱ[ℝ] Point, (M.modes e).Regular

end HearingTetrahedra.Wave.PeriodicTrace
