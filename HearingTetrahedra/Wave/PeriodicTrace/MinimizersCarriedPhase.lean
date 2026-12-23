import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedGeometry

/-!
# Time translation on compressed characteristic phase

Time translation preserves characteristic fibers and their glancing and hyperbolic types. These
are the phase-space facts used by the normalized recentering construction.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

open CompressedRays

/-- The translated time coordinate is the original coordinate plus the shift. -/
theorem time_D {v : Tet} (h : ℝ) (p : Phase v) : time (D h p) = time p + h := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- Time translation preserves the spatial coordinate. -/
theorem space_D {v : Tet} (h : ℝ) (p : Phase v) : space (D h p) = space p := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- Time translation preserves the frequency coordinate. -/
theorem freq_D {v : Tet} (h : ℝ) (p : Phase v) : freq (D h p) = freq p := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- A characteristic lift depends continuously on its time shift. -/
theorem continuous_shiftLift {v : Tet} (h : ℝ) : Continuous (shiftLift (v := v) h) := by
  apply Continuous.subtype_mk
  unfold clockShift
  fun_prop

/-- Time translation is continuous on compressed characteristic phase. -/
theorem continuous_D {v : Tet} (h : ℝ) : Continuous (D (v := v) h) := by
  apply Continuous.quotient_lift (f := fun z => piChar (shiftLift (v := v) h z))
  exact (continuous_piChar v).comp (continuous_shiftLift h)

/-- Zero shift fixes a characteristic lift. -/
@[simp] theorem shiftLift_zero {v : Tet} (z : Shell v) : shiftLift 0 z = z := by
  apply Subtype.ext
  simp [shiftLift,clockShift]

/-- Successive shifts add on characteristic lifts. -/
theorem shiftLift_add {v : Tet} (h k : ℝ) (z : Shell v) :
    shiftLift k (shiftLift h z) = shiftLift (h+k) z := by
  apply Subtype.ext
  simp [shiftLift,clockShift,add_assoc]

/-- A lift lies over a translated point exactly when its inverse shift lies
over the original point. -/
theorem fiber_D {v : Tet} (h : ℝ) {p : Phase v} {z : Shell v} :
    z ∈ fiber (D h p) ↔ shiftLift (-h) z ∈ fiber p := by
  constructor
  · intro hz
    have he := congrArg (D (-h)) hz
    rw [shift_add,add_neg_cancel,shift_zero] at he
    exact he
  · intro hz
    have he := congrArg (D h) hz
    change D h (D (-h) (piChar z)) = D h p at he
    rw [shift_add,neg_add_cancel,shift_zero] at he
    exact he

/-- The forward shift of a lift belongs to the translated fiber. -/
theorem fiber_D_forward {v : Tet} (h : ℝ) {p : Phase v} {z : Shell v}
    (hz : z ∈ fiber p) : shiftLift h z ∈ fiber (D h p) := by
  apply (fiber_D h).mpr
  simpa [shiftLift_add,add_neg_cancel,shiftLift_zero] using hz

/-- Time translation preserves the unique-lift predicate. -/
theorem glancing_D {v : Tet} (h : ℝ) (p : Phase v) :
    Glancing (D h p) ↔ Glancing p := by
  constructor
  · rintro ⟨z,hz,hu⟩
    refine ⟨shiftLift (-h) z,(fiber_D h).mp hz,?_⟩
    intro w hw
    have he := hu (shiftLift h w) (fiber_D_forward h hw)
    have he' := congrArg (shiftLift (-h)) he
    simpa [shiftLift_add,neg_add_cancel,shiftLift_zero] using he'
  · rintro ⟨z,hz,hu⟩
    refine ⟨shiftLift h z,fiber_D_forward h hz,?_⟩
    intro w hw
    have he := hu (shiftLift (-h) w) ((fiber_D h).mp hw)
    have he' := congrArg (shiftLift h) he
    simpa [shiftLift_add,add_neg_cancel,shiftLift_zero] using he'

/-- Time translation preserves the multiple-lift predicate. -/
theorem hyperbolic_D {v : Tet} (h : ℝ) (p : Phase v) :
    Hyperbolic (D h p) ↔ Hyperbolic p := by
  constructor
  · rintro ⟨z,hz,u,hu,hne⟩
    refine ⟨shiftLift (-h) z,(fiber_D h).mp hz,
      shiftLift (-h) u,(fiber_D h).mp hu,?_⟩
    intro he
    apply hne
    have he' := congrArg (shiftLift h) he
    simpa [shiftLift_add,add_neg_cancel,shiftLift_zero] using he'
  · rintro ⟨z,hz,u,hu,hne⟩
    refine ⟨shiftLift h z,fiber_D_forward h hz,shiftLift h u,fiber_D_forward h hu,?_⟩
    intro he
    apply hne
    have he' := congrArg (shiftLift (-h)) he
    simpa [shiftLift_add,neg_add_cancel,shiftLift_zero] using he'

end HearingTetrahedra.Wave.PeriodicTrace
