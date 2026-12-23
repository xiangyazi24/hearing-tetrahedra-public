import HearingTetrahedra.FourFacePaths.Billiards
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Compressed characteristic rays in a flat tetrahedron

Vasy, Annals of Mathematics 168 (2008), Definition 1.1 and Propositions 5.2–5.5. On an open
face, where the boundary is flat, the condition is that the path is straight.
-/

noncomputable section
namespace HearingTetrahedra.CompressedRays
open TetraGram FourFacePaths
open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

/-- A tetrahedron specified by its four vertices (nondegeneracy is a theorem hypothesis). -/
abbrev Tet := Face → Point
/-- Ordinary Euclidean spacetime cotangent coordinates, with metric-identified covectors. -/
abbrev Ambient := (Point × ℝ) × (Point × ℝ)

/-- Common kernel of the active barycentric gradients. -/
def tangent (v : Tet) (x : Point) : Submodule ℝ Point where
  carrier := {w | ∀ i ∈ faces v x, ⟪grad v i, w⟫ = 0}
  zero_mem' := by intro i hi; simp
  add_mem' := by intro x y hx hy i hi; rw [inner_add_right, hx i hi, hy i hi, add_zero]
  smul_mem' := by intro a x hx i hi; rw [real_inner_smul_right, hx i hi, mul_zero]

/-- Equality of spatial base, time, frequency and all stratum-tangent covector evaluations. -/
def Same (v : Tet) (a b : Ambient) : Prop :=
  a.1.1 = b.1.1 ∧ a.1.2 = b.1.2 ∧ a.2.2 = b.2.2 ∧
  ∀ w ∈ tangent v a.1.1, ⟪w, a.2.1⟫ = ⟪w, b.2.1⟫

/-- Ordinary nonzero wave characteristic covectors over the closed tetrahedron. -/
abbrev Shell (v : Tet) := {a : Ambient // Inside v a.1.1 ∧
  a.2.2 ≠ 0 ∧ ‖a.2.1‖ ^ 2 = a.2.2 ^ 2}

/-- Restriction of ordinary compression to the characteristic shell. -/
def shellRel (v : Tet) : Setoid (Shell v) where
  r a b := Same v a.val b.val
  iseqv := {
    refl := fun _ => ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
    symm := by
      intro a b h
      refine ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,?_⟩
      intro w hw
      exact (h.2.2.2 w (by rwa [h.1])).symm
    trans := by
      intro a b d h k
      refine ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,?_⟩
      intro w hw
      exact (h.2.2.2 w hw).trans (k.2.2.2 w (h.1 ▸ hw)) }

/-- Compressed characteristic phase with the coinduced quotient topology. -/
abbrev Phase (v : Tet) := Quotient (shellRel v)

/-- Project an ordinary wave-characteristic lift. -/
def piChar {v : Tet} (a : Shell v) : Phase v := Quotient.mk (shellRel v) a

/-- The characteristic compression is continuous for the quotient topology. -/
theorem continuous_piChar (v : Tet) : Continuous (@piChar v) :=
  continuous_quotient_mk'

/-- Descended spatial coordinate. -/
def space {v : Tet} : Phase v → Point :=
  Quotient.lift (fun a : Shell v => a.val.1.1) (fun _ _ h => h.1)
/-- Descended time coordinate. -/
def time {v : Tet} : Phase v → ℝ :=
  Quotient.lift (fun a : Shell v => a.val.1.2) (fun _ _ h => h.2.1)
/-- Descended time-frequency coordinate. -/
def freq {v : Tet} : Phase v → ℝ :=
  Quotient.lift (fun a : Shell v => a.val.2.2) (fun _ _ h => h.2.2.1)

/-- Ordinary characteristic lifts of a compressed point. -/
def fiber {v : Tet} (p : Phase v) : Set (Shell v) := {z | piChar z = p}
/-- Exactly one characteristic lift. -/
def Glancing {v : Tet} (p : Phase v) : Prop := ∃! z : Shell v, z ∈ fiber p
/-- At least two distinct characteristic lifts. -/
def Hyperbolic {v : Tet} (p : Phase v) : Prop :=
  ∃ z ∈ fiber p, ∃ u ∈ fiber p, z ≠ u

/-- Ordinary cotangent coordinates off the zero section. -/
def punctured (a : Ambient) : Prop := a.2 ≠ (0 : Point × ℝ)

/-- Smooth ordinary tests invariant under compression off the zero section. -/
structure Test (v : Tet) where
  fn : Ambient → ℝ
  smooth : ∀ a, Inside v a.1.1 → punctured a → ContDiffAt ℝ ∞ fn a
  invariant : ∀ a b, Inside v a.1.1 → Inside v b.1.1 →
    punctured a → punctured b → Same v a b → fn a = fn b

/-- Every characteristic lift is off the zero section. -/
private theorem notZero {v : Tet} (z : Shell v) : punctured z.val := by
  intro h
  exact z.property.2.1 (congrArg Prod.snd h)

/-- A smooth compression-invariant test descends to the phase space. -/
def Test.down {v : Tet} (F : Test v) : Phase v → ℝ :=
  Quotient.lift (fun a : Shell v => F.fn a.val) (by
    intro a b hab
    exact F.invariant _ _ a.property.1 b.property.1 (notZero a) (notZero b) hab)

/-- Hamilton vector field of the wave symbol τ²−|ξ|². -/
def hp (a : Ambient) : Ambient := (((-2:ℝ) • a.2.1, 2*a.2.2), (0,0))
/-- Ordinary straight Hamilton orbit with affine parameter h. -/
def straight (a : Ambient) (h : ℝ) : Ambient := a + h • hp a

/-- Vasy's three interval conditions with the proven flat open-face clause. -/
def IntervalBrokenRay (v : Tet) (I : Set ℝ) (γ : ℝ → Phase v) : Prop :=
  I.OrdConnected ∧ ContinuousOn γ I ∧
  (∀ s ∈ I, Glancing (γ s) → ∀ z ∈ fiber (γ s), ∀ F : Test v,
    HasDerivWithinAt (fun u => F.down (γ u))
      ((fderiv ℝ F.fn z.val) (hp z.val)) I s) ∧
  (∀ s ∈ I, Hyperbolic (γ s) → ∀ᶠ u in 𝓝[I] s,
    u = s ∨ faces v (space (γ u)) ≠ faces v (space (γ s))) ∧
  (∀ s ∈ I, Glancing (γ s) → (faces v (space (γ s))).card = 1 →
    ∀ z ∈ fiber (γ s), ∀ᶠ u in 𝓝[I] s, ∃ w : Shell v,
      w.val = straight z.val (u-s) ∧ piChar w = γ u)

/-- Translate only the ordinary time coordinate. -/
def clockShift (h : ℝ) (a : Ambient) : Ambient := ((a.1.1,a.1.2+h),a.2)
/-- Translate a characteristic lift in time. -/
def shiftLift {v : Tet} (h : ℝ) (a : Shell v) : Shell v :=
  ⟨clockShift h a.val,a.property⟩
/-- Time translation descends to compressed characteristic phase. -/
def D {v : Tet} (h : ℝ) : Phase v → Phase v :=
  Quotient.lift (fun a => piChar (shiftLift h a)) (by
    intro a b hab
    exact Quotient.sound ⟨hab.1,congrArg (fun t : ℝ => t+h) hab.2.1,hab.2.2.1,hab.2.2.2⟩)

/-- Zero translation fixes every compressed covector. -/
theorem shift_zero {v : Tet} (p : Phase v) : D 0 p = p := by
  induction p using Quotient.inductionOn with
  | _ z => exact Quotient.sound ⟨rfl,add_zero _,rfl,fun _ _ => rfl⟩
/-- Successive time translations add. -/
theorem shift_add {v : Tet} (h k : ℝ) (p : Phase v) : D k (D h p) = D (h+k) p := by
  induction p using Quotient.inductionOn with
  | _ z => exact Quotient.sound ⟨rfl,add_assoc _ _ _,rfl,fun _ _ => rfl⟩

/-- Normalized physical rays are on τ=-1 and solve the Hamilton law at time -2s. -/
def Normalized (v : Tet) (Γ : ℝ → Phase v) : Prop :=
  (∀ u, time (Γ u) = u ∧ freq (Γ u) = -1) ∧
  IntervalBrokenRay v univ (fun s => Γ (-2*s))
/-- Physical periodicity is spacetime time covariance. -/
def Covariant {v : Tet} (Γ : ℝ → Phase v) (L : ℝ) : Prop :=
  ∀ u, Γ (u+L) = D L (Γ u)
/-- Shift the chosen origin and recenter time at zero. -/
def recenter {v : Tet} (h : ℝ) (Γ : ℝ → Phase v) (u : ℝ) :=
  D (-h) (Γ (u+h))

/-- Recentered translation preserves period covariance. -/
theorem recenter_covariant {v : Tet} {Γ : ℝ → Phase v} {L : ℝ}
    (per : Covariant Γ L) (h : ℝ) : Covariant (recenter h Γ) L := by
  intro u
  change D (-h) (Γ ((u+L)+h)) = D L (D (-h) (Γ (u+h)))
  rw [show (u+L)+h=(u+h)+L by ring, per,shift_add,shift_add]
  rw [add_comm L (-h)]

open WithLp Matrix

/-- Cartesian vector in Euclidean three-space. -/
def xyz (x y z : ℝ) : Point := toLp 2 ![x,y,z]
/-- Point on the common perpendicular of the two opposite edges. -/
def axis (x : ℝ) : Point := xyz x 0 0
/-- Squared norm of an axial covector. -/
theorem axis_norm_sq (d : ℝ) : ‖axis d‖^2 = d^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp [axis,xyz,pow_two]

/-- The straight Hamilton line has the specified Hamilton velocity. -/
theorem straight_deriv (a : Ambient) (s : ℝ) :
    HasDerivAt (fun u : ℝ => straight a (u-s)) (hp a) s := by
  have h := (((hasDerivAt_id s).sub_const s).smul_const (hp a)).const_add a
  simpa [straight] using h

end HearingTetrahedra.CompressedRays
