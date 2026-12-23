import HearingTetrahedra.Wave.FirstArrival.OrdinaryPhysicalRows
import HearingTetrahedra.Wave.FirstArrival.HullCount
import HearingTetrahedra.Wave.FirstArrival.AcuteCharts
import HearingTetrahedra.Wave.FirstArrival.TwoInsertionCharts
import HearingTetrahedra.FirstActive.Uniform

/-! # Strict altitude clearance and the finite ordinary physical census -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes (SparseRightAngles)
open scoped RealInnerProductSpace

namespace HearingTetrahedra.FirstActive

/-- A finite first clock is strictly below twice the least altitude if
there cannot be two right pairings incident to the same face. -/
theorem firstClock_strict_altitude {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : NonDiametral v) (hr : SparseRightAngles (grad v))
    {L : ℝ} (hc : firstActive v = (L : WithTop ℝ)) :
    L < 2*minAltitude v := by
  by_cases hw : width v < minAltitude v
  · have hb := firstActive_le_two_mul_min_of_nonDiametral hv hn
    rw [hc, min_eq_right hw.le] at hb
    exact (WithTop.coe_le_coe.mp hb).trans_lt (mul_lt_mul_of_pos_left hw (by norm_num))
  have hw' : minAltitude v ≤ width v := le_of_not_gt hw
  obtain ⟨i,hi⟩ := exists_altitude_eq_minAltitude v
  let σ := Equiv.swap 0 i
  let w := v ∘ σ
  have hV : AffineIndependent ℝ w := hv.comp_embedding σ.toEmbedding
  have hW : NonDiametral w := (nonDiametral_permute v hv σ).mpr hn
  have h0 : altitude w 0 = minAltitude v := by
    rw [altitude_permute v hv σ]
    simpa [σ, Equiv.swap_apply_left] using hi
  have hp : 0 < minAltitude v := by
    rw [← h0, altitude]
    apply inv_pos.mpr
    apply norm_pos_iff.mpr
    obtain ⟨j,hj⟩ := exists_ne (0 : Face)
    have hh := bary_sub w 0 (w 0) (w j)
    rw [bary_vertex w hV, bary_vertex w hV, if_pos rfl, if_neg hj.symm, sub_zero] at hh
    intro e
    rw [e,inner_zero_left] at hh
    exact one_ne_zero hh
  let c : ℝ := (minAltitude v)⁻¹
  have hcp : 0 < c := inv_pos.mpr hp
  let u := c • w
  have hu : AffineIndependent ℝ u := affineIndependent_smul w hV hcp
  have hnu : NonDiametral u := (nonDiametral_smul w hV hcp).mpr hW
  have hone : altitude u 0 = 1 := by
    rw [altitude_smul w hV hcp,h0]
    exact inv_mul_cancel₀ hp.ne'
  have huw : 1 ≤ width u := by
    rw [width_smul w hV hcp,width_permute v hv σ, ← inv_mul_cancel₀ hp.ne']
    exact mul_le_mul_of_nonneg_left hw' hcp.le
  have hor (a b : Fin 3) (h : ⟪altitudeNormals u a, altitudeNormals u b⟫ = 0) :
      ⟪grad v (σ a.succ),grad v (σ b.succ)⟫ = 0 := by
    simp only [altitudeNormals, u, grad_smul w hV hcp, w, grad_permute v hv σ,
      real_inner_smul_left, real_inner_smul_right] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hcp.ne'))).resolve_left
      (inv_ne_zero hcp.ne')
  have hnt : ¬ TwoRightDots (altitudeNormals u) := by
    rintro ⟨a,b,d,hab,had,hbd,hab',had'⟩
    obtain ⟨mate,hm⟩ := hr
    have inj : Function.Injective (fun a : Fin 3 => σ a.succ) :=
      σ.injective.comp (Fin.succ_injective _)
    have hb := (hm _ _ (inj.ne hab)).2 (hor _ _ hab')
    have hd := (hm _ _ (inj.ne had)).2 (hor _ _ had')
    exact hbd (inj (hb.trans hd.symm))
  have hs : firstActive u < 2 :=
    (firstActive_lt_two_or_twoRightDots hu hone huw (by
      simpa only [normalSlack,AltitudeOrders.normalSlack,altitudeNormals,
        altitudeBaseNormal,Equiv.refl_apply] using hnu.pos_slack (Equiv.refl Face))).resolve_right hnt
  have hclockw : firstActive w = (L : WithTop ℝ) :=
    (firstActive_permute v hv σ).trans hc
  have hne : {t | FeasibleTriangle w t}.Nonempty := by
    by_contra nh
    simp [firstActive,nh] at hclockw
  rw [firstActive_smul w hV hcp hne,hclockw] at hs
  have hreal : c*L < 2 := by
    exact WithTop.coe_lt_coe.mp (show ((c*L : ℝ) : WithTop ℝ) < ((2:ℝ) : WithTop ℝ) by
      rw [WithTop.coe_mul]; exact hs)
  apply lt_of_mul_lt_mul_left _ hcp.le
  calc
    c*L < 2 := hreal
    _ = c*(2*minAltitude v) := by dsimp [c]; field_simp [hp.ne']

end HearingTetrahedra.FirstActive

namespace HearingTetrahedra.Wave.FirstArrival

open FirstActive

/-- Enumerate the physical rows once per minimizing hull, after a geometric
row builder has been applied to each hull. The cardinality does not depend on
the number of orderings of the corners of a hull. -/
theorem enumerateOrdinaryHullRows {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (hclock : firstActive v = (L : WithTop ℝ))
    (row : ∀ S, Rigidity.MinimizingContactSet v L S →
      ∃ r : Rigidity.PhysicalRow v hv L hL, r.contact = S) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  classical
  let K := {S : Set Point // Rigidity.MinimizingContactSet v L S}
  have hs := minimizing_hulls_at_most_six hv L
  let : Finite K := hs.1
  let : Fintype K := Fintype.ofFinite K
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra nh
    simp [firstActive,nh] at hclock
  obtain ⟨t,ht,he,hm⟩ := exists_firstActive_minimizer hv hne
  have hLt : trianglePerimeter t = L := WithTop.coe_injective (he.symm.trans hclock)
  let k₀ : K := ⟨Rigidity.contactSet t, t, rfl, ht, hLt, hm⟩
  let : Nonempty K := ⟨k₀⟩
  let e := (Fintype.equivFin K).symm
  have hp : 0 < Fintype.card K := Fintype.card_pos
  have hb : Fintype.card K ≤ 6 := by simpa only [Nat.card_eq_fintype_card] using hs.2
  obtain ⟨rows,hrow⟩ := complete_of_finite_hull_cover hv hL hp e e.bijective
    (fun i => row _ (e i).property)
  exact ⟨_,hp,hb,rows,hrow⟩

end HearingTetrahedra.Wave.FirstArrival
