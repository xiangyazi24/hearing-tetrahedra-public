import HearingTetrahedra.ContactTypes.NineTypes

/-!
# Vanishing of the partition numerator under legal support rechartings

Division-free transverse product; no choice of unit direction and no positivity hypothesis on a
numerator.

Numerator transformations.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths
open scoped RealInnerProductSpace

/-- Squared axial length times the inner product of the transverse projections. -/
def transversePair (Z X Y : Point) : ℝ :=
  ‖Z‖^2*⟪X,Y⟫-⟪X,Z⟫*⟪Y,Z⟫

/-- The midpoint sphere equation, in the original area units. -/
theorem midpoint_dot {X Z : Point} (hx : ‖X-(1/2:ℝ) • Z‖=‖Z‖/2) :
    ⟪X,Z⟫=‖X‖^2 := by
  have he := congrArg (fun x : ℝ => x^2) hx
  change ‖X-(1/2:ℝ) • Z‖^2=(‖Z‖/2)^2 at he
  rw [norm_sub_sq_real,real_inner_smul_right,half_norm] at he
  linarith

/-- With both insertions saturated the exact numerator is minus twice the
division-free transverse product. -/
theorem numerator_saturated {Z X Y : Point}
    (hx : ‖X-(1/2:ℝ) • Z‖=‖Z‖/2) (hy : ‖Y-(1/2:ℝ) • Z‖=‖Z‖/2) :
    numerator (![0,X,Z,Y] : Face → Point) = -2*transversePair Z X Y := by
  have ex := midpoint_dot hx; have ey := midpoint_dot hy
  simp only [numerator,transversePair,Matrix.cons_val,zero_sub,norm_neg,norm_sub_sq_real,
    real_inner_comm Z Y,ex,← ey]
  ring

end HearingTetrahedra.ContactTypes
