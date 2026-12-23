import HearingTetrahedra.GermFormula.InsertionPhysicalScale
import HearingTetrahedra.GermFormula.InsertionOrderGeometry

/-! # The directed normal and the pole scale -/
noncomputable section
namespace HearingTetrahedra.GermFormula.InsertionRay
open TetraGram CumulativeOrders ContactTypes HeatPairs Real
open scoped InnerProductSpace

/-- Endpoints of the edge common to the two retained faces. -/
def edgeChord (v : Face → Point) (σ : Equiv.Perm Face) := v (σ 2)-v (σ 3)

/-- A canonically oriented transverse line: the fourth (third) normalized
step has positive (negative) pairing with this unit vector. -/
def orientedAxis (v : Face → Point) (σ : Equiv.Perm Face) : Point :=
  ‖edgeChord v σ‖⁻¹ • edgeChord v σ

def physicalFrequency (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  2 * Rigidity.cumulativeRadius v / ‖edgeChord v σ‖

theorem edgeChord_norm_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : 0<‖edgeChord v σ‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hv.injective.ne (σ.injective.ne (by decide))))

theorem axis_unit {v : Face → Point} (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    ‖orientedAxis v σ‖=1 := by
  unfold orientedAxis
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (edgeChord_norm_pos hv σ)),
    inv_mul_cancel₀ (edgeChord_norm_pos hv σ).ne']

/-- All four transverse projections are exact. They fix the normalization of the pole after the
change of variable from `lambda` to `w = lambda / (2R)`. -/
theorem axis_pairings {v : Face → Point} (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face)
    (j : Face) :
    ⟪orientedAxis v σ,stepAt v σ j⟫_ℝ =
      ‖edgeChord v σ‖⁻¹ * ((if j=3 then 1 else 0)-(if j=2 then 1 else 0)) := by
  have hv0 := (volume_pos v hv).ne'
  rw [orientedAxis,stepAt,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (steps v (σ j)) (edgeChord v σ)]
  simp only [edgeChord,steps_inner_sub,Equiv.apply_eq_iff_eq]
  field_simp [hv0, (edgeChord_norm_pos hv σ).ne']
  ; ring

/-- The retained minor determines the edge length; no separate
cross-product orientation or analytic assumption is needed. -/
theorem retained_root_eq_edge {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    sqrt (retainedMinor v σ) = (3/2)*volume v*‖edgeChord v σ‖ := by
  have h01 := σ.injective.ne (by decide : (0:Face)≠1)
  have h23 := σ.injective.ne (by decide : (2:Face)≠3)
  have hset : ({σ 0,σ 1} : Finset Face)ᶜ = {σ 2,σ 3} := by
    ext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq]
    fin_cases i <;> decide
  have hl := edgeLength_eq_dist v h23 hset
  rw [dist_eq_norm] at hl
  have hh := faceArea_mul_sin v (σ 0) (σ 1) h01
  rw [hl] at hh
  have hV := volume_pos v hv
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (retainedMinor_pos hv σ).le]
  change retainedMinor v σ = (3/2*volume v*‖v (σ 2)-v (σ 3)‖)^2
  rw [← hh]
  have h := sin_dihedral_sq_mul v (σ 0) (σ 1)
  change _ = retainedMinor v σ at h
  rw [← h]
  ring

/-- Exact positive slope: pole frequency divided by the area of the
normalized merged pair. This is the quantity multiplying w in the
longitudinal/tangential chart, not the pole frequency alone. -/
theorem physical_slope {v σ} (hv : AffineIndependent ℝ v) (hg : InsertionGeometry v σ)
    {weight : ℝ} (hw : 0<weight) :
    (insertionTerm v weight σ).slope =
      physicalFrequency v σ / (sqrt (mergedMinor v σ)/(3*volume v)^2) := by
  let t := insertionTerm v weight σ
  let g := sqrt (retainedMinor v σ)
  let c := sqrt (mergedMinor v σ)
  let L := ‖edgeChord v σ‖
  have hg0 : 0<g := sqrt_pos.mpr (retainedMinor_pos hv σ)
  have hc0 : 0<c := sqrt_pos.mpr (mergedMinor_pos hv σ)
  have hL : 0<L := edgeChord_norm_pos hv σ
  have hV := volume_pos v hv
  have hR := hg.radius_pos hv
  have hE : g = 3/2*volume v*L := retained_root_eq_edge hv σ
  have h1 : g^2 = retainedMinor v σ := sq_sqrt (retainedMinor_pos hv σ).le
  have h2 : c^2 = mergedMinor v σ := sq_sqrt (mergedMinor_pos hv σ).le
  have V := hg.values hv hw
  have hs : 0<t.slope := V.centered.slope_pos
  have hr : t.slope*c*g = (3*volume v)^3*Rigidity.cumulativeRadius v := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,h2,h1,mul_assoc,V.slope_sq, ← three_volume_mul_cumulativeRadius hv,
      volumeMinor]; ring
  rw [hE] at hr
  change t.slope = (2*Rigidity.cumulativeRadius v/L)/(c/(3*volume v)^2)
  have ht : t.slope*c*L = 2*Rigidity.cumulativeRadius v*(3*volume v)^2 := by
    apply mul_left_cancel₀ (show (3/2:ℝ)*volume v≠0 by positivity)
    linear_combination hr
  calc
    t.slope = (t.slope*c*L)/(c*L) := by field_simp [hc0.ne',hL.ne']
    _ = (2*Rigidity.cumulativeRadius v/L)/(c/(3*volume v)^2) := by
      rw [ht]; field_simp [hc0.ne',hL.ne',hV.ne']

end HearingTetrahedra.GermFormula.InsertionRay
