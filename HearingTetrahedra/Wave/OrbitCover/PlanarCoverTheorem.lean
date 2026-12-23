import HearingTetrahedra.Wave.OrbitCover.PlanarCoverTopology
import HearingTetrahedra.Wave.OrbitCover.PlanarCoverOrientation
import HearingTetrahedra.Wave.RowEvaluation.OrbitCoverStatements

/-! # The carrier of a planar row

The local datum is a chronological word of retained contacts in the three open-edge
boxes. The lemma below converts that input to phase isolation by metric saturation, not by
assuming an equality of carriers. The analytic row identifier is used only to select the
separate geometric hull construction.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths
open HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ActiveRow

namespace HearingTetrahedra.Wave.OrbitCover

/-- A chronological visit to the specified geometric vertices, followed
by the next visit to the first vertex one period later. -/
def OrderedPlanarVisit (y : Path) (L : ℝ) (X Y Z : Point) : Prop :=
  ∃ a b c : ℝ, a < b ∧ b < c ∧ c < a+L ∧ y a = X ∧ y b = Y ∧ y c = Z

private theorem phase_representative {L : ℝ} (hL : 0 < L) (a s : ℝ) :
    ∃ n : ℤ, s + (n : ℝ)*L ∈ Ico a (a+L) := by
  refine ⟨-⌊(s-a)/L⌋, ?_⟩
  have hlo := Int.floor_le ((s-a)/L)
  have hhi := Int.lt_floor_add_one ((s-a)/L)
  rw [le_div_iff₀ hL] at hlo
  rw [div_lt_iff₀ hL] at hhi
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Two rays of the perimeter with the same ordered geometric contact
vertices are phase shifts. -/
theorem phase_eq_of_ordered_planar_visit {v : Face → Point} {X Y Z : Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ rays v L)
    (len : trianglePerimeter (X,Y,Z) = L)
    (uy : OrderedPlanarVisit y L X Y Z) (uz : OrderedPlanarVisit z L X Y Z) :
    z ∈ range (timeShift y) := by
  obtain ⟨a,b,c,hab,hbc,hca,hya,hyb,hyc⟩ := uy
  obtain ⟨a',b',c',hab',hbc',hca',hza,hzb,hzc⟩ := uz
  have Lpos : 0 < L := by linarith
  have yl := lipschitz_of_periodicRay hy
  have zl := lipschitz_of_periodicRay hz
  have yp := PeriodicRay.periodic hy
  have zp := PeriodicRay.periodic hz
  have ly : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L := by
    rw [hya, hyb, hyc]
    exact len
  have lz : dist (z a') (z b') + dist (z b') (z c') + dist (z c') (z a') = L := by
    rw [hza, hzb, hzc]
    exact len
  obtain ⟨e₁,e₂,e₃⟩ := cyclic_distances_eq yl yp hab.le hbc.le hca.le ly
  obtain ⟨e₁',e₂',e₃'⟩ := cyclic_distances_eq zl zp hab'.le hbc'.le hca'.le lz
  let d := a'-a
  have ha : a+d=a' := by dsimp only [d]; ring
  have hb : b+d=b' := by
    rw [hya,hyb] at e₁
    rw [hza,hzb] at e₁'
    dsimp only [d]
    linarith
  have hc : c+d=c' := by
    rw [hyb,hyc] at e₂
    rw [hzb,hzc] at e₂'
    linarith
  have hD : (a+L)+d=a'+L := by linarith
  have leg {l r l' r' w : ℝ} (hl : l < r) (hl' : l' < r')
      (ed : dist (y l) (y r) = r-l) (ed' : dist (z l') (z r') = r'-l')
      (al : l+d=l') (ar : r+d=r') (el : y l = z l') (er : y r = z r')
      (hw : w ∈ Icc l r) : y w = z (w+d) := by
    have hw' : w+d ∈ Icc l' r' := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [saturated_leg_eq_lineMap yl hl hw ed,
      saturated_leg_eq_lineMap zl hl' hw' ed', el, er,
      show w-l = w+d-l' by linarith, show r-l = r'-l' by linarith]
  have local_eq (w : ℝ) (hw : w ∈ Ico a (a+L)) : y w = z (w+d) := by
    by_cases hwb : w ≤ b
    · exact leg hab hab' e₁ e₁' ha hb (hya.trans hza.symm) (hyb.trans hzb.symm) ⟨hw.1,hwb⟩
    · by_cases hwc : w ≤ c
      · exact leg hbc hbc' e₂ e₂' hb hc (hyb.trans hzb.symm) (hyc.trans hzc.symm)
          ⟨(not_le.mp hwb).le, hwc⟩
      · exact leg hca hca' e₃ e₃' hc hD (hyc.trans hzc.symm)
          ((yp a).trans (hya.trans (hza.symm.trans (zp a').symm)))
          ⟨(not_le.mp hwc).le, hw.2.le⟩
  have all_eq (w : ℝ) : y w = z (w+d) := by
    obtain ⟨n, hn⟩ := phase_representative Lpos a w
    calc
      y w = y (w + (n : ℝ)*L) := (yp.int_mul n w).symm
      _ = z (w + (n : ℝ)*L+d) := local_eq _ hn
      _ = z ((w+d)+(n : ℝ)*L) := by congr 1; ring
      _ = z (w+d) := zp.int_mul n (w+d)
  refine ⟨-d, ContinuousMap.ext (fun w => ?_)⟩
  rw [timeShift_apply, all_eq, show w + -d + d = w by ring]

/-- Local contact rigidity in geometric rather than orbit terms. In the
planar application this is obtained by open-edge bypass exclusion, by
splitting at retained hits, and by the common developed axis. It has not
been inferred from continuity of the spatial projection alone. -/
def OpenEdgePlanarVisits (v : Face → Point) (L : ℝ) (y : Path) (X Y Z : Point) : Prop :=
  ∀ z ∈ range (timeShift y), ∃ U : Set Path, IsOpen U ∧ z ∈ U ∧
    ∀ q ∈ U ∩ rays v L, OrderedPlanarVisit q L X Y Z

/-- The statement on the visits implies the local topological statement. -/
theorem phase_isolation_of_open_edge_visits {v : Face → Point} {L : ℝ} {y : Path} {X Y Z : Point}
    (hy : y ∈ rays v L) (h : OrderedPlanarVisit y L X Y Z)
    (len : trianglePerimeter (X,Y,Z) = L)
    (hloc : OpenEdgePlanarVisits v L y X Y Z) :
    ∀ z ∈ range (timeShift y), ∃ U : Set Path, IsOpen U ∧ z ∈ U ∧
      U ∩ rays v L ⊆ range (timeShift y) := by
  intro z hz
  obtain ⟨U, ho, hzu, hq⟩ := hloc z hz
  exact ⟨U, ho, hzu, fun _ hU => phase_eq_of_ordered_planar_visit hy hU.2 len h (hq _ hU)⟩

/-- Reversing an ordered visit reverses the order after keeping the first
vertex as the origin. -/
theorem reverse_ordered_planar_visit {y : Path} {L : ℝ} {X Y Z : Point}
    (hp : Function.Periodic y L) (h : OrderedPlanarVisit y L X Y Z) :
    OrderedPlanarVisit (reversePath y) L X Z Y := by
  obtain ⟨a,b,c,hab,hbc,hca,ha,hb,hc⟩ := h
  refine ⟨-(a+L), -c, -b, by linarith, by linarith, by linarith,
    ?_, ?_, ?_⟩
  · change y (-(-(a+L))) = X
    simpa only [neg_neg, hp a] using ha
  · change y (-(-c)) = Z
    simpa only [neg_neg] using hc
  · change y (-(-b)) = Y
    simpa only [neg_neg] using hb

/-- Two directed phase components from ordered visits on both sides.
Reversal and time translation are the symmetries of this ray space. The local
input consists of visiting the geometric feet, not of identifying carriers. -/
theorem planar_carrier_of_open_edge_visits {v : Face → Point} {L : ℝ} {K : Set Path} {y : Path}
    {X Y Z : Point} (hL : 0 < L) (hK : K ∈ carriers v L) (hy : y ∈ K)
    (len : trianglePerimeter (X,Y,Z) = L) (order : OrderedPlanarVisit y L X Y Z)
    (shift : ∀ z ∈ rays v L, ∀ s, timeShift z s ∈ rays v L)
    (reverse : ∀ z ∈ rays v L, reversePath z ∈ rays v L)
    (forwards : OpenEdgePlanarVisits v L y X Y Z)
    (backwards : OpenEdgePlanarVisits v L (reversePath y) X Z Y) :
    K = range (timeShift y) ∪ range (timeShift (reversePath y)) := by
  have ray := carrier_subset hK hy
  have backwards_len : trianglePerimeter (X,Z,Y) = L := by
    change dist X Z + dist Z Y + dist Y X = L
    change dist X Y + dist Y Z + dist Z X = L at len
    rw [dist_comm X Z, dist_comm Z Y, dist_comm Y X]
    linarith
  exact planar_carrier_eq_of_local_isolation hL hK hy shift reverse
    (phase_isolation_of_open_edge_visits ray order len forwards)
    (phase_isolation_of_open_edge_visits (reverse y ray)
      (reverse_ordered_planar_visit (PeriodicRay.periodic ray) order) backwards_len backwards)

end HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The planar orbit-cover statement for ordinary as well as cap-planar
physical rows. -/
def PlanarOrbitCover : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        ∀ i, PlanarRow (rows i).row →
          ∀ K ∈ carriers v L, Carries v L K (rows i).contact →
            ∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y))

/-- The geometric hull construction required from the physical census, including the cap-planar
row. It says nothing about nearby rays. -/
def PlanarCensusHull : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        ∀ i, PlanarRow (rows i).row →
          ∃ (a b c d : Face) (X Y Z : Point),
            PlanarHingeCertificate v a b c d X Y Z ∧ (rows i).contact = contactSet (X,Y,Z)

end HearingTetrahedra.Wave.RowEvaluation
