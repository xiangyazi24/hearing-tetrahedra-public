import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed

/-!
# Reversal of generalized broken bicharacteristics

Reversing time and the spatial covector is an involution on characteristic phase. It preserves
normalization and reverses the Hamilton parameter, so the reversed spatial path is again a
normalized periodic ray.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.PeriodicTrace

open CompressedRays

/-- Reverse time and the spatial covector. -/
def reverseAmbient (a : Ambient) : Ambient := ((a.1.1,-a.1.2),(-a.2.1,a.2.2))

/-- The derivative of the time-and-covector reversal. -/
def reverseLinear : Ambient →L[ℝ] Ambient :=
  (((ContinuousLinearMap.fst ℝ Point ℝ).comp
      (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))).prod
    (-(ContinuousLinearMap.snd ℝ Point ℝ).comp
      (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ)))).prod
  ((-(ContinuousLinearMap.fst ℝ Point ℝ).comp
      (ContinuousLinearMap.snd ℝ (Point × ℝ) (Point × ℝ))).prod
    ((ContinuousLinearMap.snd ℝ Point ℝ).comp
      (ContinuousLinearMap.snd ℝ (Point × ℝ) (Point × ℝ))))

/-- Reversal has the explicit linear derivative above. -/
theorem hasFDerivAt_reverseAmbient (a : Ambient) :
    HasFDerivAt reverseAmbient (reverseLinear) a := by
  unfold reverseAmbient
  apply HasFDerivAt.prodMk
  · apply HasFDerivAt.prodMk
    · exact hasFDerivAt_fst.comp a hasFDerivAt_fst
    · exact (hasFDerivAt_snd.comp a hasFDerivAt_fst).neg
  · apply HasFDerivAt.prodMk
    · exact (hasFDerivAt_fst.comp a hasFDerivAt_snd).neg
    · exact hasFDerivAt_snd.comp a hasFDerivAt_snd

/-- Reversal is involutive on ordinary covectors. -/
@[simp] theorem reverseAmbient_involutive (a : Ambient) :
    reverseAmbient (reverseAmbient a) = a := by
  simp [reverseAmbient]

/-- Reversal preserves the characteristic shell. -/
def reverseLift {v : Tet} (a : Shell v) : Shell v :=
  ⟨reverseAmbient a.val, by
    rcases a.property with ⟨hi,hf,hn⟩
    exact ⟨hi,hf,by simpa only [reverseAmbient,norm_neg] using hn⟩⟩

/-- Reversal descends to compressed characteristic phase. -/
def reversePiChar {v : Tet} : Phase v → Phase v :=
  Quotient.lift (fun a => piChar (reverseLift a)) (by
    intro a b hab
    exact Quotient.sound ⟨hab.1,congrArg Neg.neg hab.2.1,hab.2.2.1,
      fun w hw => by
        change inner ℝ w (-a.val.2.1) = inner ℝ w (-b.val.2.1)
        rw [inner_neg_right,inner_neg_right,hab.2.2.2 w hw]⟩)

/-- Reversal depends continuously on the characteristic lift. -/
theorem continuous_reverseLift {v : Tet} : Continuous (reverseLift (v := v)) := by
  apply Continuous.subtype_mk
  unfold reverseAmbient
  fun_prop

/-- Reversal is continuous on compressed characteristic phase. -/
theorem continuous_reversePiChar {v : Tet} : Continuous (reversePiChar (v := v)) := by
  apply Continuous.quotient_lift (f := fun z => piChar (reverseLift z))
  exact (continuous_piChar v).comp continuous_reverseLift

/-- Reversal of a lift is involutive. -/
@[simp] theorem reverseLift_involutive {v : Tet} (z : Shell v) :
    reverseLift (reverseLift z) = z := by
  apply Subtype.ext
  exact reverseAmbient_involutive z.val

/-- Reversal of a compressed point is involutive. -/
@[simp] theorem reversePiChar_involutive {v : Tet} (p : Phase v) :
    reversePiChar (reversePiChar p) = p := by
  induction p using Quotient.inductionOn with
  | _ z =>
    change piChar (reverseLift (reverseLift z)) = piChar z
    rw [reverseLift_involutive]

/-- Reversal preserves the spatial coordinate. -/
theorem space_reversePiChar {v : Tet} (p : Phase v) :
    space (reversePiChar p) = space p := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- Reversal negates the time coordinate. -/
theorem time_reversePiChar {v : Tet} (p : Phase v) :
    time (reversePiChar p) = -time p := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- Reversal sends a time translation to its negative. -/
theorem reversePiChar_D {v : Tet} (h : ℝ) (p : Phase v) :
    reversePiChar (D h p) = D (-h) (reversePiChar p) := by
  induction p using Quotient.inductionOn with
  | _ z =>
    change piChar (reverseLift (shiftLift h z)) =
      piChar (shiftLift (-h) (reverseLift z))
    apply Quotient.sound
    refine ⟨rfl,?_,rfl,fun _ _ => rfl⟩
    simp [reverseLift,shiftLift,clockShift,reverseAmbient]
    ring

/-- Reversal preserves the frequency coordinate. -/
theorem freq_reversePiChar {v : Tet} (p : Phase v) :
    freq (reversePiChar p) = freq p := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- A lift belongs to the reversed fiber exactly when its reverse belongs to
the original fiber. -/
theorem reverse_fiber {v : Tet} {p : Phase v} {z : Shell v} :
    z ∈ fiber (reversePiChar p) ↔ reverseLift z ∈ fiber p := by
  constructor
  · intro hz
    have he := congrArg reversePiChar hz
    rw [reversePiChar_involutive] at he
    exact he
  · intro hz
    have he := congrArg reversePiChar hz
    change reversePiChar (reversePiChar (piChar z)) = reversePiChar p at he
    rw [reversePiChar_involutive] at he
    exact he

/-- Reversal preserves a nonzero covector. -/
theorem punctured_reverseAmbient (a : Ambient) (hp : punctured a) :
    punctured (reverseAmbient a) := by
  intro he
  apply hp
  simp only [reverseAmbient,Prod.ext_iff] at he ⊢
  exact ⟨neg_eq_zero.mp he.1, he.2⟩

/-- Reversal preserves the unique-lift predicate. -/
theorem glancing_reversePiChar {v : Tet} (p : Phase v) :
    Glancing (reversePiChar p) ↔ Glancing p := by
  constructor
  · rintro ⟨z,hz,hu⟩
    refine ⟨reverseLift z,reverse_fiber.mp hz,?_⟩
    intro w hw
    have he := hu (reverseLift w) (congrArg reversePiChar hw)
    simpa only [reverseLift_involutive] using congrArg reverseLift he
  · rintro ⟨z,hz,hu⟩
    refine ⟨reverseLift z,congrArg reversePiChar hz,?_⟩
    intro w hw
    have he := hu (reverseLift w) (reverse_fiber.mp hw)
    simpa only [reverseLift_involutive] using congrArg reverseLift he

/-- Reversal preserves the multiple-lift predicate. -/
theorem hyperbolic_reversePiChar {v : Tet} (p : Phase v) :
    Hyperbolic (reversePiChar p) ↔ Hyperbolic p := by
  constructor
  · rintro ⟨z,hz,u,hu,hne⟩
    refine ⟨reverseLift z,reverse_fiber.mp hz,reverseLift u,reverse_fiber.mp hu,?_⟩
    intro he
    apply hne
    simpa only [reverseLift_involutive] using congrArg reverseLift he
  · rintro ⟨z,hz,u,hu,hne⟩
    refine ⟨reverseLift z,congrArg reversePiChar hz,reverseLift u,congrArg reversePiChar hu,?_⟩
    intro he
    apply hne
    simpa only [reverseLift_involutive] using congrArg reverseLift he

/-- Pull an invariant test back by the time-and-covector reversal. -/
def Test.reverse {v : Tet} (F : Test v) : Test v where
  fn := fun a => F.fn (reverseAmbient a)
  smooth := by
    intro a ha hp
    exact (F.smooth (reverseAmbient a) ha (punctured_reverseAmbient a hp)).comp a (by
      unfold reverseAmbient
      fun_prop)
  invariant := by
    intro a b ha hb pa pb hs
    apply F.invariant (reverseAmbient a) (reverseAmbient b) ha hb
      (punctured_reverseAmbient a pa) (punctured_reverseAmbient b pb)
    exact ⟨hs.1,congrArg Neg.neg hs.2.1,hs.2.2.1,
      fun w hw => by
        change inner ℝ w (-a.2.1) = inner ℝ w (-b.2.1)
        rw [inner_neg_right,inner_neg_right,hs.2.2.2 w hw]⟩

/-- The reversed test descends to the reversed compressed point. -/
theorem Test.down_reverse {v : Tet} (F : Test v) (p : Phase v) :
    (Test.reverse F).down p = F.down (reversePiChar p) := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- The Hamilton vector is negated by the linear reversal. -/
theorem reverseLinear_hp (a : Ambient) :
    reverseLinear (CompressedRays.hp a) = -CompressedRays.hp (reverseAmbient a) := by
  rcases a with ⟨⟨x,t⟩,ξ,τ⟩
  apply Prod.ext
  · apply Prod.ext
    · simp [reverseLinear,reverseAmbient,CompressedRays.hp]
    · simp [reverseLinear,reverseAmbient,CompressedRays.hp]
  · simp [reverseLinear,reverseAmbient,CompressedRays.hp]

/-- The Hamilton derivative of a reversed test is the negative derivative at
the reversed lift. -/
theorem fderiv_reverse {v : Tet} (F : Test v) (a : Ambient)
    (ha : Inside v a.1.1) (hp : punctured a) :
    fderiv ℝ (Test.reverse F).fn a (CompressedRays.hp a) =
      -fderiv ℝ F.fn (reverseAmbient a) (CompressedRays.hp (reverseAmbient a)) := by
  have hc := fderiv_comp a
    ((F.smooth (reverseAmbient a) ha (punctured_reverseAmbient a hp)).differentiableAt (by simp))
    (hasFDerivAt_reverseAmbient a).differentiableAt
  change (fderiv ℝ (F.fn ∘ reverseAmbient) a) (CompressedRays.hp a) = _
  rw [hc,(hasFDerivAt_reverseAmbient a).fderiv]
  change fderiv ℝ F.fn (reverseAmbient a) (reverseLinear (CompressedRays.hp a)) = _
  rw [reverseLinear_hp]
  simp

/-- A straight Hamilton orbit reverses its parameter under the involution. -/
theorem straight_reverse (a : Ambient) (d : ℝ) :
    reverseAmbient (straight (reverseAmbient a) d) = straight a (-d) := by
  rcases a with ⟨⟨x,t⟩,ξ,τ⟩
  apply Prod.ext <;> simp [reverseAmbient,straight,CompressedRays.hp] ; ring

/-- All three clauses of a compressed ray are preserved by the time-and-covector reversal and
reversal of the Hamilton parameter. -/
theorem intervalBrokenRay_reverse_univ {v : Tet} (γ : ℝ → Phase v)
    (hg : IntervalBrokenRay v univ γ) :
    IntervalBrokenRay v univ (fun s => reversePiChar (γ (-s))) := by
  rcases hg with ⟨hconn,hcont,hderiv,hhyper,hglance⟩
  refine ⟨hconn,?_,?_,?_,?_⟩
  · exact continuous_reversePiChar.comp_continuousOn
      (hcont.comp continuousOn_neg (fun _ _ => mem_univ _))
  · intro s hs hgz z hz F
    have hz' : reverseLift z ∈ fiber (γ (-s)) := reverse_fiber.mp hz
    have hd := hderiv (-s) hs ((glancing_reversePiChar _).mp hgz) (reverseLift z) hz'
      (Test.reverse F)
    have hp : HasDerivWithinAt (fun u : ℝ => -u) (-1) univ s := (hasDerivWithinAt_neg (x := s) (s := univ))
    have hc := hd.comp s hp (fun _ _ => mem_univ _)
    have hpun : punctured (reverseLift z).val := by
      intro he
      exact (reverseLift z).property.2.1 (congrArg Prod.snd he)
    rw [fderiv_reverse F _ (reverseLift z).property.1 hpun] at hc
    have hz0 : reverseAmbient (reverseLift z).val = z.val := reverseAmbient_involutive z.val
    rw [hz0] at hc
    simpa only [Function.comp_def,Test.down_reverse,ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_apply,mul_neg,mul_one,neg_neg] using hc
  · intro s hs hh
    have he := hhyper (-s) hs ((hyperbolic_reversePiChar _).mp hh)
    rw [nhdsWithin_univ] at he ⊢
    filter_upwards [continuous_neg.continuousAt.tendsto.eventually he] with u hu
    rcases hu with heq | hu
    · exact Or.inl (by linarith)
    · exact Or.inr (by simpa only [space_reversePiChar] using hu)
  · intro s hs hg hc z hz
    have hz' : reverseLift z ∈ fiber (γ (-s)) := reverse_fiber.mp hz
    have hg' : Glancing (γ (-s)) := (glancing_reversePiChar _).mp hg
    have hc' : (faces v (space (γ (-s)))).card = 1 := by simpa only [space_reversePiChar] using hc
    have he := hglance (-s) hs hg' hc' (reverseLift z) hz'
    rw [nhdsWithin_univ] at he ⊢
    filter_upwards [continuous_neg.continuousAt.tendsto.eventually he] with u hu
    obtain ⟨w,hw,hwp⟩ := hu
    refine ⟨reverseLift w,?_,?_⟩
    · change reverseAmbient w.val = straight z.val (u-s)
      rw [← neg_neg (u-s),← straight_reverse (a := z.val) (d := -(u-s))]
      have he : -(u-s) = (-u)-(-s) := by ring
      rw [he]
      exact congrArg reverseAmbient hw
    · change reversePiChar (piChar w) = reversePiChar (γ (-u))
      exact congrArg reversePiChar hwp

/-- Reversal preserves normalization of a compressed physical ray. -/
theorem normalized_reverse {v : Tet} {Γ : ℝ → Phase v}
    (h : Normalized v Γ) : Normalized v (fun u => reversePiChar (Γ (-u))) := by
  refine ⟨?_,?_⟩
  · intro u
    rw [time_reversePiChar,(h.1 (-u)).1,freq_reversePiChar,(h.1 (-u)).2]
    simp
  · convert intervalBrokenRay_reverse_univ (fun s => Γ (-2*s)) h.2 using 1 ; ring_nf

/-- Reversal of a normalized periodic spatial path is a normalized periodic ray. -/
theorem periodicRay_reversePath {v : Fin 4 → Point} {L : ℝ} {y : Path}
    (hy : PeriodicRay v L y) : PeriodicRay v L (reversePath y) := by
  obtain ⟨Γ,hn,hc,hs⟩ := hy
  refine ⟨fun u => reversePiChar (Γ (-u)),normalized_reverse hn,?_,?_⟩
  · intro u
    change reversePiChar (Γ (-(u+L))) = D L (reversePiChar (Γ (-u)))
    have hp := hc (-u-L)
    rw [show -u-L+L = -u by ring] at hp
    have he := congrArg (D (-L)) hp
    rw [shift_add,add_neg_cancel,shift_zero] at he
    rw [show -(u+L) = -u-L by ring,← he,reversePiChar_D,neg_neg]
  · intro u
    rw [space_reversePiChar,hs (-u)]
    rfl

end HearingTetrahedra.Wave.PeriodicTrace
