import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# The differential field of meromorphic germs

The field of meromorphic germs of one complex variable, with differentiation in the
complex variable and constant field ℂ, is the setting for the one-variable
exponential specialization of Ax, "On Schanuel's conjectures" (1971).
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace HearingTetrahedra.AxSchanuel

/-- The subring of punctured germs represented by meromorphic functions. -/
def meromorphicSubring (a : ℂ) : Subring (Germ (𝓝[≠] a) ℂ) where
  carrier := {x | ∃ f : ℂ → ℂ, MeromorphicAt f a ∧ (f : Germ (𝓝[≠] a) ℂ) = x}
  zero_mem' := ⟨0, MeromorphicAt.const 0 a, rfl⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 a, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

/-- The type of meromorphic germs at the point `a`. Two representatives
determine the same germ when they agree on some punctured neighborhood of `a`. -/
abbrev MeromorphicGerm (a : ℂ) : Type := ↥(meromorphicSubring a)

/-- The meromorphic germ represented by a meromorphic function. -/
def meromorphicGerm (a : ℂ) (f : ℂ → ℂ) (hf : MeromorphicAt f a) : MeromorphicGerm a :=
  ⟨(f : Germ (𝓝[≠] a) ℂ), ⟨f, hf, rfl⟩⟩

/-- The meromorphic germ represented by an analytic function. -/
def analyticGerm (a : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f a) : MeromorphicGerm a :=
  meromorphicGerm a f hf.meromorphicAt

/-- Two meromorphic representatives have the same germ exactly when they agree
on a punctured neighborhood. -/
theorem meromorphicGerm_eq_iff {a : ℂ} {f g : ℂ → ℂ}
    {hf : MeromorphicAt f a} {hg : MeromorphicAt g a} :
    meromorphicGerm a f hf = meromorphicGerm a g hg ↔ f =ᶠ[𝓝[≠] a] g :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- A meromorphic representative determines the zero germ exactly when it
vanishes on a punctured neighborhood. -/
theorem meromorphicGerm_eq_zero_iff {a : ℂ} {f : ℂ → ℂ} {hf : MeromorphicAt f a} :
    meromorphicGerm a f hf = 0 ↔ f =ᶠ[𝓝[≠] a] 0 := by
  change meromorphicGerm a f hf = meromorphicGerm a 0 (MeromorphicAt.const 0 a) ↔ _
  exact meromorphicGerm_eq_iff

/-- Every meromorphic germ has a meromorphic representative. -/
theorem exists_meromorphicGerm {a : ℂ} (x : MeromorphicGerm a) :
    ∃ f : ℂ → ℂ, ∃ hf : MeromorphicAt f a, x = meromorphicGerm a f hf := by
  obtain ⟨f, hf, heq⟩ := x.property
  exact ⟨f, hf, Subtype.ext heq.symm⟩

/-- The meromorphic germs form a field. Indeed, a nonzero meromorphic germ
has no zeros in a sufficiently small punctured neighborhood and its
pointwise reciprocal is meromorphic. -/
instance meromorphicGermField (a : ℂ) : Field (MeromorphicGerm a) :=
  Field.ofIsUnitOrEqZero fun x => by
    obtain ⟨f, hf, rfl⟩ := exists_meromorphicGerm x
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact Or.inr (meromorphicGerm_eq_zero_iff.mpr h)
    · refine Or.inl (IsUnit.of_mul_eq_one (meromorphicGerm a f⁻¹ hf.inv) ?_)
      apply Subtype.ext
      change (↑(f * f⁻¹) : Germ (𝓝[≠] a) ℂ) = ↑(1 : ℂ → ℂ)
      apply Germ.coe_eq.mpr
      filter_upwards [h] with z hz
      exact mul_inv_cancel₀ hz

/-- The constant field enters the meromorphic germs by constant functions. -/
def meromorphicGermConst (a : ℂ) : ℂ →+* MeromorphicGerm a where
  toFun c := meromorphicGerm a (fun _ => c) (MeromorphicAt.const c a)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The complex algebra of meromorphic germs uses the constant embedding. -/
instance meromorphicGermAlgebra (a : ℂ) : Algebra ℂ (MeromorphicGerm a) :=
  (meromorphicGermConst a).toAlgebra

/-- The complex constant embedding gives characteristic zero. -/
instance meromorphicGermCharZero (a : ℂ) : CharZero (MeromorphicGerm a) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (MeromorphicGerm a)).injective

/-- A constant function represents the image of its value under the algebra map. -/
@[simp] theorem meromorphicGerm_const (a c : ℂ) :
    meromorphicGerm a (fun _ => c) (MeromorphicAt.const c a) =
      algebraMap ℂ (MeromorphicGerm a) c := rfl

/-- Differentiation acts on punctured germs and preserves meromorphy. -/
def germDerivativeFun (a : ℂ) (x : MeromorphicGerm a) : MeromorphicGerm a :=
  ⟨Germ.map' (deriv : (ℂ → ℂ) → ℂ → ℂ) (fun _ _ h => h.nhdsNE_deriv) x.1, by
    obtain ⟨f, hf, heq⟩ := x.property
    rw [← heq]
    exact ⟨deriv f, hf.deriv, rfl⟩⟩

/-- The derivative of a meromorphic germ is represented by the ordinary derivative
of any meromorphic representative. -/
@[simp] theorem germDerivativeFun_apply (a : ℂ) (f : ℂ → ℂ) (hf : MeromorphicAt f a) :
    germDerivativeFun a (meromorphicGerm a f hf) =
      meromorphicGerm a (deriv f) hf.deriv := rfl

/-- Differentiation of meromorphic germs is a derivation over the complex numbers. -/
def germDerivation (a : ℂ) : Derivation ℂ (MeromorphicGerm a) (MeromorphicGerm a) where
  toFun := germDerivativeFun a
  map_add' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_meromorphicGerm x
    obtain ⟨g, hg, rfl⟩ := exists_meromorphicGerm y
    apply Subtype.ext
    change (↑(deriv (f + g)) : Germ (𝓝[≠] a) ℂ) = ↑(deriv f + deriv g)
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    exact deriv_add hfz.differentiableAt hgz.differentiableAt
  map_smul' c x := by
    obtain ⟨f, hf, rfl⟩ := exists_meromorphicGerm x
    rw [Algebra.smul_def, Algebra.smul_def]
    apply Subtype.ext
    change (↑(deriv (fun z => c * f z)) : Germ (𝓝[≠] a) ℂ) =
      ↑(fun z => c * deriv f z)
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => deriv_const_mul_field c
  map_one_eq_zero' := by
    apply Subtype.ext
    change (↑(deriv (1 : ℂ → ℂ)) : Germ (𝓝[≠] a) ℂ) = ↑(0 : ℂ → ℂ)
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => deriv_const z 1
  leibniz' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_meromorphicGerm x
    obtain ⟨g, hg, rfl⟩ := exists_meromorphicGerm y
    rw [smul_eq_mul, smul_eq_mul]
    apply Subtype.ext
    change (↑(deriv (f * g)) : Germ (𝓝[≠] a) ℂ) =
      ↑(f * deriv g + g * deriv f)
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    rw [deriv_mul hfz.differentiableAt hgz.differentiableAt]
    simp only [Pi.add_apply, Pi.mul_apply, mul_comm (deriv f z) (g z), add_comm]

/-- Applying the derivation to a meromorphic representative takes its ordinary derivative. -/
@[simp] theorem germDerivation_apply (a : ℂ) (f : ℂ → ℂ) (hf : MeromorphicAt f a) :
    germDerivation a (meromorphicGerm a f hf) =
      meromorphicGerm a (deriv f) hf.deriv := rfl

/-- If the derivative vanishes on a punctured neighborhood, the meromorphic
order is either zero or infinite. A nonzero finite order would decrease by
one under differentiation. -/
theorem meromorphicOrderAt_zero_or_top_of_deriv {a : ℂ} {f : ℂ → ℂ}
    (hd : deriv f =ᶠ[𝓝[≠] a] 0) :
    meromorphicOrderAt f a = 0 ∨ meromorphicOrderAt f a = ⊤ := by
  have htop : meromorphicOrderAt (deriv f) a = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hd
  cases ho : meromorphicOrderAt f a with
  | top => exact Or.inr rfl
  | coe n =>
    by_cases hn : n = 0
    · subst n
      exact Or.inl rfl
    · have h := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn) ho
      have hc : (⊤ : WithTop ℤ) = ((n - 1 : ℤ) : WithTop ℤ) := htop.symm.trans h
      exact (WithTop.coe_ne_top hc.symm).elim

/-- A meromorphic function with zero derivative on a punctured neighborhood
is constant on a punctured neighborhood. -/
theorem eventuallyEq_const_of_meromorphic_deriv {a : ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicAt f a) (hd : deriv f =ᶠ[𝓝[≠] a] 0) :
    ∃ c : ℂ, f =ᶠ[𝓝[≠] a] (fun _ => c) := by
  rcases meromorphicOrderAt_zero_or_top_of_deriv hd with h₀ | htop
  · obtain ⟨g, hg, -, hfg⟩ :=
      (meromorphicOrderAt_eq_int_iff (n := 0) hf).mp (by simpa using h₀)
    have hfg' : f =ᶠ[𝓝[≠] a] g := by
      change ∀ᶠ z in 𝓝[≠] a, f z = g z
      simpa only [zpow_zero, one_smul] using hfg
    have hdg : deriv g =ᶠ[𝓝[≠] a] 0 := hfg'.nhdsNE_deriv.symm.trans hd
    have hg' : AnalyticAt ℂ (fun z => g z - g a) a := hg.sub analyticAt_const
    have hdg' : deriv (fun z => g z - g a) =ᶠ[𝓝[≠] a] 0 := by
      rw [deriv_sub_const_fun]
      exact hdg
    have htop' : meromorphicOrderAt (fun z => g z - g a) a = ⊤ := by
      rcases meromorphicOrderAt_zero_or_top_of_deriv hdg' with h₀' | htop'
      · exfalso
        obtain ⟨u, hu, hun, hgu⟩ :=
          (meromorphicOrderAt_eq_int_iff (n := 0) hg'.meromorphicAt).mp
            (by simpa using h₀')
        have hgu' : (fun z => g z - g a) =ᶠ[𝓝[≠] a] u := by
          change ∀ᶠ z in 𝓝[≠] a, g z - g a = u z
          simpa only [zpow_zero, one_smul] using hgu
        have hgu'' :=
          (hg'.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hu.continuousAt).mp hgu'
        have hu₀ := hgu''.eq_of_nhds
        exact hun (by simpa only [sub_self] using hu₀.symm)
      · exact htop'
    refine ⟨g a, ?_⟩
    filter_upwards [hfg', meromorphicOrderAt_eq_top_iff.mp htop'] with z hz hz'
    exact hz.trans (sub_eq_zero.mp hz')
  · exact ⟨0, meromorphicOrderAt_eq_top_iff.mp htop⟩

/-- The field of constants of the meromorphic derivation consists precisely of
the images of complex numbers under the constant embedding. -/
theorem germDerivation_eq_zero_iff (a : ℂ) (x : MeromorphicGerm a) :
    germDerivation a x = 0 ↔ x ∈ Set.range (algebraMap ℂ (MeromorphicGerm a)) := by
  constructor
  · obtain ⟨f, hf, rfl⟩ := exists_meromorphicGerm x
    intro hd
    rw [germDerivation_apply, meromorphicGerm_eq_zero_iff] at hd
    obtain ⟨c, heq⟩ := eventuallyEq_const_of_meromorphic_deriv hf hd
    refine ⟨c, ?_⟩
    rw [← meromorphicGerm_const]
    exact meromorphicGerm_eq_iff.mpr heq.symm
  · rintro ⟨c, rfl⟩
    exact (germDerivation a).map_algebraMap c

/-- Analytic representatives determine equal meromorphic germs exactly when
they agree on a full neighborhood of the center. -/
theorem analyticGerm_eq_iff {a : ℂ} {f g : ℂ → ℂ}
    {hf : AnalyticAt ℂ f a} {hg : AnalyticAt ℂ g a} :
    analyticGerm a f hf = analyticGerm a g hg ↔ f =ᶠ[𝓝 a] g :=
  meromorphicGerm_eq_iff.trans
    (hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg.continuousAt)

/-- The exponential of an analytic germ is a nonzero meromorphic germ. -/
theorem analyticGerm_exp_ne_zero (a : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f a) :
    analyticGerm a (fun z => Complex.exp (f z)) hf.cexp' ≠ 0 := by
  intro h
  have heq := meromorphicGerm_eq_zero_iff.mp h
  have hz := heq.exists
  obtain ⟨z, hz⟩ := hz
  exact Complex.exp_ne_zero (f z) hz

/-- The exponential of an analytic germ satisfies the logarithmic derivative
equation used in Ax's theorem. -/
theorem germDerivation_exp (a : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f a) :
    germDerivation a (analyticGerm a (fun z => Complex.exp (f z)) hf.cexp') =
      analyticGerm a (fun z => Complex.exp (f z)) hf.cexp' *
        germDerivation a (analyticGerm a f hf) := by
  apply Subtype.ext
  change (↑(deriv (fun z => Complex.exp (f z))) : Germ (𝓝[≠] a) ℂ) =
    ↑(fun z => Complex.exp (f z) * deriv f z)
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz
  exact deriv_cexp hz.differentiableAt

/-- A finite family of meromorphic germs rationally linearly independent
modulo constant germs has rationally linearly independent derivatives. -/
theorem linearIndependent_germDerivation {ι : Type*} [Fintype ι] (a : ℂ)
    (y : ι → MeromorphicGerm a)
    (hy : ∀ (q : ι → ℚ) (c : ℂ), ∑ i, q i • y i = algebraMap ℂ (MeromorphicGerm a) c →
      ∀ i, q i = 0) :
    LinearIndependent ℚ (fun i => germDerivation a (y i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro q h
  have hD : germDerivation a (∑ i, q i • y i) = 0 := by
    rw [map_sum]
    simpa only [map_rat_smul] using h
  obtain ⟨c, hc⟩ := (germDerivation_eq_zero_iff a _).mp hD
  exact hy q c hc.symm

/-- Rational linear independence modulo constant analytic germs, expressed
as a local condition on functions, implies rational linear independence
of their derivatives in the meromorphic field. -/
theorem linearIndependent_analyticGermDerivation {ι : Type*} [Fintype ι] (a : ℂ)
    (y : ι → ℂ → ℂ) (hy : ∀ i, AnalyticAt ℂ (y i) a)
    (hind : ∀ (q : ι → ℚ) (c : ℂ),
      (fun z => ∑ i, (q i : ℂ) * y i z) =ᶠ[𝓝 a] (fun _ => c) → ∀ i, q i = 0) :
    LinearIndependent ℚ (fun i => germDerivation a (analyticGerm a (y i) (hy i))) := by
  classical
  refine linearIndependent_germDerivation a (fun i => analyticGerm a (y i) (hy i)) ?_
  intro q c h
  apply hind q c
  have hs : AnalyticAt ℂ (fun z => ∑ i, (q i : ℂ) * y i z) a :=
    Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hy i)
  have hg : analyticGerm a (fun z => ∑ i, (q i : ℂ) * y i z) hs =
      ∑ i, q i • analyticGerm a (y i) (hy i) := by
    apply Subtype.ext
    change Germ.coeRingHom (𝓝[≠] a) (fun z => ∑ i, (q i : ℂ) * y i z) =
      (meromorphicSubring a).subtype (∑ i, q i • analyticGerm a (y i) (hy i))
    have heq : (fun z => ∑ i, (q i : ℂ) * y i z) =
        ∑ i, (fun z => (q i : ℂ) * y i z) := by
      funext z
      rw [Finset.sum_apply]
    rw [heq, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Rat.cast_smul_eq_qsmul ℂ, Algebra.smul_def]
    rfl
  have hc : analyticGerm a (fun _ => c) analyticAt_const =
      algebraMap ℂ (MeromorphicGerm a) c := rfl
  exact analyticGerm_eq_iff.mp (hg.trans (h.trans hc.symm))

end HearingTetrahedra.AxSchanuel
