import HearingTetrahedra.ContactRate.ContactGeometry
import HearingTetrahedra.AreaNormals.OpenFeet

/-! # Nonzero jumps and positive widths of physical rows -/

noncomputable section
namespace HearingTetrahedra.ContactRate
open TetraGram CumulativeOrders ContactTypes AreaNormals Matrix WithLp
open scoped BigOperators

/-- The physical normal of one label in the length units of the bridge. -/
def normalCoordinate (v : Face → Point) (i : Face) (z : Fin 3) : ℝ :=
  outwardAreaVector v i z / (3*volume v)

/-- Pairing with an edge from inside to outside the selected set proves
that every nonempty proper partial sum of area normals is nonzero. -/
theorem proper_area_ne (v : Face → Point) (hv : AffineIndependent ℝ v)
    (D : Finset Face) (hn : D.Nonempty) (hp : D ≠ Finset.univ) :
    (∑ i ∈ D, outwardAreaVector v i) ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := hn
  obtain ⟨k,hk⟩ : ∃ k : Face, k ∉ D := by
    by_contra! hall
    exact hp (Finset.eq_univ_of_forall hall)
  intro he
  have hd := congrArg (fun q : Vec => ofLp (v j - v k) ⬝ᵥ q) he
  change ofLp (v j-v k) ⬝ᵥ (∑ i ∈ D, outwardAreaVector v i) =
    ofLp (v j-v k) ⬝ᵥ (0 : Vec) at hd
  simp only [dotProduct_zero,dotProduct_sum,outward_dot_sub,
    ← Finset.mul_sum,Finset.sum_sub_distrib] at hd
  have hj' : (∑ i ∈ D, if i = j then (1:ℝ) else 0) = 1 := by simp [hj]
  have hk' : (∑ i ∈ D, if i = k then (1:ℝ) else 0) = 0 := by simp [hk]
  rw [hj',hk'] at hd
  have hpos := abs_pos.mpr (signedContent_ne_zero v hv)
  linarith

/-- All physical squared jump costs have a strictly positive common lower
bound. -/
theorem physical_jump_cost (v : Face → Point) (hv : AffineIndependent ℝ v) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : Finset Face, D.Nonempty → D ≠ Finset.univ →
      κ ≤ ∑ z : Fin 3, (∑ i ∈ D, normalCoordinate v i z)^2 := by
  classical
  let E (D : Finset Face) : ℝ := ∑ z : Fin 3, (∑ i ∈ D, normalCoordinate v i z)^2
  have Ep (D : Finset Face) (hn : D.Nonempty) (hp : D ≠ Finset.univ) : 0 < E D := by
    obtain ⟨z,hz⟩ : ∃ z : Fin 3, (∑ i ∈ D, normalCoordinate v i z) ≠ 0 := by
      by_contra! hall
      apply proper_area_ne v hv D hn hp
      funext z
      have h := hall z
      simp only [normalCoordinate,← Finset.sum_div] at h
      have hV : (3 * volume v) ≠ 0 := (mul_pos three_pos (volume_pos v hv)).ne'
      simpa only [Finset.sum_apply,Pi.zero_apply] using (div_eq_zero_iff.mp h).resolve_right hV
    exact (sq_pos_of_ne_zero hz).trans_le
      (Finset.single_le_sum (f := fun z : Fin 3 => (∑ i ∈ D, normalCoordinate v i z)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ z))
  let S := Finset.univ.filter (fun D : Finset Face => D.Nonempty ∧ D ≠ Finset.univ)
  have hm : ({0} : Finset Face) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hS : S.Nonempty := ⟨_,hm⟩
  have hA := hS.image E
  refine ⟨(S.image E).min' hA, ?_, ?_⟩
  · obtain ⟨D,hD,he⟩ := Finset.mem_image.mp ((S.image E).min'_mem hA)
    rw [← he]
    exact Ep D (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hD).2.2
  · intro D hn hp
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem E
      (Finset.mem_filter.mpr ⟨Finset.mem_univ D,hn,hp⟩ : D ∈ S))

/-- Every positive pivot has a distinct positive-weight companion. Otherwise
the center would be the only supported point, forcing the attained radius to
vanish despite affine independence. -/
theorem positive_companion (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) (a : Face) (ha : 0 < (certificate v k).weight a) :
    ∃ j : Face, j ≠ a ∧ 0 < (certificate v k).weight j := by
  classical
  let p := points v k
  let r := certificate v k
  have hi : Function.Injective p := (points_affineIndependent v hv k).injective
  by_contra! hn
  have hz (i : Face) (hne : i ≠ a) : r.weight i = 0 :=
    le_antisymm (hn i hne) (r.simplex.1 i)
  have ha1 : r.weight a = 1 := by
    have hsum := r.simplex.2
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ h => hz i h)] at hsum
    exact hsum
  have hc : mean p r.weight = p a := by
    unfold mean
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun i _ h => by rw [hz i h,zero_smul]),ha1,one_smul]
  have ht : ‖p a - mean p r.weight‖ = r.radius := r.touches a ha
  rw [hc,sub_self,norm_zero] at ht
  obtain ⟨j,hj⟩ := exists_ne a
  have he : ‖p j - p a‖ ≤ 0 := by
    have h : ‖p j - mean p r.weight‖ ≤ r.radius := r.encloses j
    rwa [hc,← ht] at h
  exact hj (hi (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))))

/-- Every attained row offers a positive pivot and positive remaining mass. -/
theorem pivot_and_free_mass (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    ∃ a : Face, 0 < (certificate v k).weight a ∧
      0 < ∑ i ∈ Finset.univ.erase a, (certificate v k).weight i := by
  classical
  let w := (certificate v k).weight
  obtain ⟨a,ha⟩ : ∃ a : Face, 0 < w a := by
    by_contra! h
    have hsum : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    have hone : ∑ i, w i = 1 := (certificate v k).simplex.2
    linarith
  obtain ⟨j,hj,hpos⟩ := positive_companion v hv k a ha
  refine ⟨a,ha,hpos.trans_le ?_⟩
  exact Finset.single_le_sum (f := w) (fun i _ => (certificate v k).simplex.1 i)
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)

end HearingTetrahedra.ContactRate
