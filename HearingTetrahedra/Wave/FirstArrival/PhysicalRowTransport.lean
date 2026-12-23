import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge
import HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport
import Mathlib.Tactic

/-!
# Returning physical rows and censuses to original length units

A positive dilation and a face relabeling suffice for the coordinate-free
product chart. The analytic row itself does not change. The contact triangle
and both feet return to original units, and completeness is transported by
the bijection of minimizing hulls.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.AreaNormals (Vec len opening footDisplacement)
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.CumulativeOrders (outwardGradient)
open Matrix WithLp Real
open scoped Pointwise

namespace HearingTetrahedra.Wave.FirstArrival

private theorem key_eq_of_parameters {k k' : Key}
    (hQ : k.Q = k'.Q) (hs : k.skew = k'.skew) (ha : k.angle = k'.angle) :
    k = k' := by
  cases k
  cases k'
  cases hQ
  cases hs
  cases ha
  rfl

private theorem frozenOfAngle_eq_of_angle_eq {k : Key} {x y : ℝ}
    (h : x = y) (hx : |x| < π / 2) (hy : |y| < π / 2) :
    Rigidity.frozenOfAngle k x hx = Rigidity.frozenOfAngle k y hy := by
  subst y
  rfl

private theorem normalized_frozen_as_lengths (v : Face → Point)
    (hv : AffineIndependent ℝ v) (L : ℝ) (hL : 0 < L)
    (ρ : Equiv.Perm Face) (k : Key) :
    let w := Rigidity.periodVertices v L hL
    Rigidity.areaFrozenAngle v L hL ρ k = arcsin
      ((len (baryNormal w (ρ 0)) - len (baryNormal w (ρ 1)) * cos k.angle) / k.Q) := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  change arcsin ((faceArea w (ρ 0) - faceArea w (ρ 1) * cos k.angle) /
       ((3 * volume w) * k.Q)) = arcsin
      ((len (baryNormal w (ρ 0)) - len (baryNormal w (ρ 1)) * cos k.angle) / k.Q)
  rw [len_bary w hw, len_bary w hw]
  congr 1
  have hp : (3 * volume w) ≠ 0 := (mul_pos (by norm_num) (volume_pos w hw)).ne'
  field_simp [hp,k.Qpos.ne']

private theorem area_order_iff_gradient_order (v : Face → Point)
    (hv : AffineIndependent ℝ v) (i j : Face) :
    faceArea v i ≤ faceArea v j ↔ ‖grad v i‖ ≤ ‖grad v j‖ := by
  rw [← len_baryNormal_norm v hv i, ← len_baryNormal_norm v hv j,
    len_bary v hv, len_bary v hv]
  exact (div_le_div_iff_of_pos_right (mul_pos (by norm_num) (volume_pos v hv))).symm

private theorem transported_key_law {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face) (s t : ℝ)
    (hr : let w := Rigidity.periodVertices v L hL
          ∃ μ : ℝ, footDisplacement w ρ s t = μ • (baryNormal w (ρ 2) + baryNormal w (ρ 3)))
    (hm : let w := Rigidity.periodVertices v L hL
          len (mirrorChord (unitVec (baryNormal w (ρ 2))) (unitVec (baryNormal w (ρ 3)))
            (footDisplacement w ρ s t)) = 2)
    (ha : let w := Rigidity.periodVertices v L hL
          ∀ z : ℤ, π / opening (baryNormal w (ρ 0)) (baryNormal w (ρ 1)) ≠ (z : ℝ)) :
    let w := Rigidity.periodVertices v L hL
    let k := keyOfMark w (Rigidity.affineIndependent_periodVertices hv L hL) ρ s t hr hm ha
    k.skew * sin k.angle = (2 / L) * Rigidity.normalizedKeyScale v := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  have hk := (tetrahedron_key w hw ρ s t hr hm).2
  rw [normalProduct_eq_normalizedAreaProduct w hw ρ] at hk
  change _ = Rigidity.normalizedKeyScale w at hk
  exact hk.trans (Rigidity.normalizedKeyScale_dilate (div_pos (by norm_num) hL) v)

/-- Return the marked triangle and its opposite edge feet from a relabeled,
positively dilated chart. The analytic row, including its kind and its constant term, does not change. -/
def pullbackPhysicalRow {v : Face → Point} (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (σ : Equiv.Perm Face)
    {L : ℝ} (hL : 0 < L)
    (r : Rigidity.PhysicalRow ((c • v) ∘ σ)
      ((affineIndependent_smul v hv hc).comp_embedding σ.toEmbedding)
      (c * L) (mul_pos hc hL)) : Rigidity.PhysicalRow v hv L hL := by
  let v' : Face → Point := (c • v) ∘ σ
  let hv' : AffineIndependent ℝ v' := (affineIndependent_smul v hv hc).comp_embedding σ.toEmbedding
  let hL' : 0 < c * L := mul_pos hc hL
  let w := Rigidity.periodVertices v L hL
  let w' := Rigidity.periodVertices v' (c * L) hL'
  let hw := Rigidity.affineIndependent_periodVertices hv L hL
  let hw' := Rigidity.affineIndependent_periodVertices hv' (c * L) hL'
  let e := r.ρ.trans σ
  have hp : w' = w ∘ σ := by
    change (Rigidity.periodVertices (Rigidity.dilate c v) (c * L) hL') ∘ σ = w ∘ σ
    exact congrArg (fun u : Face → Point => u ∘ σ) (Rigidity.periodVertices_dilate hc v L hL)
  have coords (i : Face) : w' (r.ρ i) = w (e i) := congrFun hp (r.ρ i)
  have normals (i : Face) : baryNormal w' (r.ρ i) = baryNormal w (e i) := by
    rw [baryNormal_eq_outwardGradient w' hw', baryNormal_eq_outwardGradient w hw]
    unfold outwardGradient
    rw [hp, grad_permute w hw]; rfl
  have disp (s t : ℝ) : footDisplacement w' r.ρ s t = footDisplacement w e s t := by
    unfold footDisplacement
    simp only [coords]
  have hr : ∃ μ : ℝ, footDisplacement w e r.s r.t =
      μ • (baryNormal w (e 2) + baryNormal w (e 3)) := by
    have h := r.radial
    change ∃ μ : ℝ, footDisplacement w' r.ρ r.s r.t =
      μ • (baryNormal w' (r.ρ 2) + baryNormal w' (r.ρ 3)) at h
    simpa only [disp, normals] using h
  have hm : len (mirrorChord (unitVec (baryNormal w (e 2)))
      (unitVec (baryNormal w (e 3))) (footDisplacement w e r.s r.t)) = 2 := by
    have h := r.measured
    change len (mirrorChord (unitVec (baryNormal w' (r.ρ 2)))
      (unitVec (baryNormal w' (r.ρ 3))) (footDisplacement w' r.ρ r.s r.t)) = 2 at h
    simpa only [disp, normals] using h
  have ha : ∀ z : ℤ, π / opening (baryNormal w (e 0)) (baryNormal w (e 1)) ≠ (z : ℝ) := by
    have h := r.active
    change ∀ z : ℤ, π / opening (baryNormal w' (r.ρ 0)) (baryNormal w' (r.ρ 1)) ≠ (z : ℝ) at h
    simpa only [normals] using h
  have sorted : faceArea v (e 0) ≤ faceArea v (e 1) := by
    have h := (area_order_iff_gradient_order v' hv' _ _).mp r.active_sorted
    change ‖grad ((c • v) ∘ σ) (r.ρ 0)‖ ≤ ‖grad ((c • v) ∘ σ) (r.ρ 1)‖ at h
    simp only [grad_permute _ (affineIndependent_smul v hv hc) σ,
      grad_smul v hv hc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] at h
    exact (area_order_iff_gradient_order v hv _ _).mpr
      (le_of_mul_le_mul_left h (inv_pos.mpr hc))
  have frozenAngle : Rigidity.areaFrozenAngle v' (c * L) hL' r.ρ r.row.key =
      Rigidity.areaFrozenAngle v L hL e r.row.key := by
    rw [normalized_frozen_as_lengths v' hv', normalized_frozen_as_lengths v hv]
    change arcsin ((len (baryNormal w' (r.ρ 0)) - len (baryNormal w' (r.ρ 1)) *
        cos r.row.key.angle) / r.row.key.Q) =
      arcsin ((len (baryNormal w (e 0)) - len (baryNormal w (e 1)) *
        cos r.row.key.angle) / r.row.key.Q)
    simp only [normals]
  have frozenChart : |Rigidity.areaFrozenAngle v L hL e r.row.key| < π/2 := by
    rw [← frozenAngle]
    exact r.frozen_chart
  let q : Triple := c⁻¹ • r.cycle
  have back : c • q = r.cycle := by
    simp only [q, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have feasible (t : Triple) : FeasibleTriangle v' (c • t) ↔ FeasibleTriangle v t :=
    (feasibleTriangle_permute _ (affineIndependent_smul v hv hc) σ _).trans
      (feasibleTriangle_smul v hv hc t)
  have feet : Rigidity.PhysicalRowFeet w e r.row := by
    refine ⟨fun h => ?_⟩
    let f := r.feet.openFeet h
    refine ⟨f.s,f.t,f.s_mem,f.t_mem,?_,?_⟩
    · have h1 := f.mirror_perp
      change footDisplacement w' r.ρ f.s f.t ⬝ᵥ (w' (r.ρ 3) - w' (r.ρ 2)).ofLp = 0 at h1
      simpa only [disp, coords] using h1
    · have h1 := f.active_perp
      change footDisplacement w' r.ρ f.s f.t ⬝ᵥ (w' (r.ρ 1) - w' (r.ρ 0)).ofLp = 0 at h1
      simpa only [disp, coords] using h1
  refine
    { row := r.row
      ρ := e
      s := r.s
      t := r.t
      radial := hr
      measured := hm
      active := ha
      key_computed := ?_
      key_law := ?_
      active_sorted := sorted
      frozen_le_half := ?_
      frozen_chart := frozenChart
      frozen_computed := ?_
      feet := feet
      cycle := q
      cycle_feasible := ?_
      cycle_least := ?_
      cycle_clock := ?_
      cycle_contact := ?_ }
  · exact r.key_computed.trans (by
      apply key_eq_of_parameters
      · change len (baryNormal w' (r.ρ 2) + baryNormal w' (r.ρ 3)) =
          len (baryNormal w (e 2) + baryNormal w (e 3))
        simp only [normals]
      · change edgeSkew (baryNormal w' (r.ρ 0)) (baryNormal w' (r.ρ 1))
          (baryNormal w' (r.ρ 2)) (baryNormal w' (r.ρ 3)) =
          edgeSkew (baryNormal w (e 0)) (baryNormal w (e 1))
            (baryNormal w (e 2)) (baryNormal w (e 3))
        simp only [normals]
      · change opening (baryNormal w' (r.ρ 0)) (baryNormal w' (r.ρ 1)) =
          opening (baryNormal w (e 0)) (baryNormal w (e 1))
        simp only [normals])
  · have law := transported_key_law hv hL e r.s r.t hr hm ha
    have hskew : r.row.key.skew =
        edgeSkew (baryNormal w (e 0)) (baryNormal w (e 1))
          (baryNormal w (e 2)) (baryNormal w (e 3)) := by
      rw [r.key_computed]
      change edgeSkew (baryNormal w' (r.ρ 0)) (baryNormal w' (r.ρ 1))
        (baryNormal w' (r.ρ 2)) (baryNormal w' (r.ρ 3)) = _
      simp only [normals]
    have hangle : r.row.key.angle =
        opening (baryNormal w (e 0)) (baryNormal w (e 1)) := by
      rw [r.key_computed]
      change opening (baryNormal w' (r.ρ 0)) (baryNormal w' (r.ρ 1)) = _
      simp only [normals]
    rw [hskew,hangle]
    exact law
  · rw [← frozenAngle]
    exact r.frozen_le_half
  · exact r.frozen_computed.trans (frozenOfAngle_eq_of_angle_eq frozenAngle _ _)
  · exact (feasible q).mp (back.symm ▸ r.cycle_feasible)
  · intro t ht
    apply le_of_mul_le_mul_left ?_ hc
    rw [← trianglePerimeter_smul q hc, ← trianglePerimeter_smul t hc, back]
    exact r.cycle_least (c • t) ((feasible t).mpr ht)
  · apply (mul_left_cancel₀ hc.ne')
    rw [← trianglePerimeter_smul q hc, back]
    exact r.cycle_clock
  · have hf : Rigidity.mirrorFoot v' r.ρ r.s = c • Rigidity.mirrorFoot v e r.s := by
      change c • v (e 2) + r.s • (c • v (e 3) - c • v (e 2)) =
        c • (v (e 2) + r.s • (v (e 3) - v (e 2)))
      rw [← smul_sub, smul_add, smul_smul, smul_smul, mul_comm r.s c]
    change c⁻¹ • r.cycle.1 = Rigidity.mirrorFoot v e r.s
    rw [r.cycle_contact, hf, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The forward dilation of the pulled-back hull is exactly the chart hull. -/
theorem pullbackPhysicalRow_contact {v : Face → Point} (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (σ : Equiv.Perm Face) {L : ℝ} (hL : 0 < L)
    (r : Rigidity.PhysicalRow ((c • v) ∘ σ)
      ((affineIndependent_smul v hv hc).comp_embedding σ.toEmbedding)
      (c * L) (mul_pos hc hL)) :
    (fun x : Point => c • x) '' (pullbackPhysicalRow hv hc σ hL r).contact = r.contact := by
  change (fun x : Point => c • x) '' Rigidity.contactSet (c⁻¹ • r.cycle) = Rigidity.contactSet r.cycle
  rw [← Rigidity.contactSet_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- No new carriers appear and none disappear under the change of units and
labels. The number of rows and their order can be preserved. -/
theorem completeFirstActiveCensus_of_relabel_smul {v : Face → Point}
    (hv : AffineIndependent ℝ v) {c : ℝ} (hc : 0 < c) (σ : Equiv.Perm Face)
    {L : ℝ} (hL : 0 < L) {n : ℕ}
    {rows : Fin n → Rigidity.PhysicalRow ((c • v) ∘ σ)
      ((affineIndependent_smul v hv hc).comp_embedding σ.toEmbedding)
      (c * L) (mul_pos hc hL)}
    (complete : Rigidity.CompleteFirstActiveCensus _ _ _ _ rows) :
    ∃ rows' : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows' := by
  let r := fun i => pullbackPhysicalRow hv hc σ hL (rows i)
  refine ⟨r, ?_⟩
  have hi (i : Fin n) : (fun x : Point => c • x) '' (r i).contact = (rows i).contact :=
    pullbackPhysicalRow_contact hv hc σ hL (rows i)
  have inj : Function.Injective (fun x : Point => c • x) := by
    intro x y h
    have hh := congrArg (fun x : Point => c⁻¹ • x) h
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hh
  change Set.BijOn (fun i => (r i).contact) Set.univ {S | Rigidity.MinimizingContactSet v L S}
  refine ⟨?_,?_,?_⟩
  · intro i hi'
    have hh : Rigidity.MinimizingContactSet ((c • v) ∘ σ) (c * L) (rows i).contact :=
      complete.1 hi'
    rw [← hi i] at hh
    exact (Rigidity.minimizingContactSet_smul_iff hv hc).mp
      ((Rigidity.minimizingContactSet_permute (affineIndependent_smul v hv hc) σ _ _).mp hh)
  · intro i hi' j hj he
    apply complete.2.1 hi' hj
    change (r i).contact = (r j).contact at he
    change (rows i).contact = (rows j).contact
    rw [← hi i, ← hi j, he]
  · intro S hS
    have hh : Rigidity.MinimizingContactSet ((c • v) ∘ σ) (c * L)
        ((fun x : Point => c • x) '' S) :=
      (Rigidity.minimizingContactSet_permute (affineIndependent_smul v hv hc) σ _ _).mpr
        (Rigidity.minimizingContactSet_smul hv hc hS)
    obtain ⟨i, hin, he⟩ := complete.2.2 hh
    refine ⟨i,hin,?_⟩
    let T := (r i).contact
    have hsame : (fun x : Point => c • x) '' T = (fun x : Point => c • x) '' S :=
      (hi i).trans he
    change T = S
    ext x
    constructor
    · intro hx
      have hmem : c • x ∈ (fun y : Point => c • y) '' T := ⟨x,hx,rfl⟩
      rw [hsame] at hmem
      obtain ⟨y,hy,heq⟩ := hmem
      rwa [inj heq] at hy
    · intro hx
      have hmem : c • x ∈ (fun y : Point => c • y) '' S := ⟨x,hx,rfl⟩
      rw [← hsame] at hmem
      obtain ⟨y,hy,heq⟩ := hmem
      rwa [inj heq] at hy

end HearingTetrahedra.Wave.FirstArrival
