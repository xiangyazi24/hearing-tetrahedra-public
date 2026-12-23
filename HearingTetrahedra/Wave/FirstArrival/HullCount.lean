import HearingTetrahedra.Wave.FirstArrival.ContactKinds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Module

/-!
# Counting minimizing contact hulls by unordered active edges

All counts below are geometric. No uniqueness of physical rows, frozen
coefficients or keys is used. The reference triangle is the midpoint of the
two candidates: if one of its sides vanishes, both endpoint sides vanish.
This choice is important when a marked contact coincides with a mirror foot.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.WedgeBounds HearingTetrahedra.FirstActive
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

private def halfSum (x y : Point) := (1 / 2 : ℝ) • (x + y)

private theorem half_sub (a b c d : Point) :
    halfSum a b - halfSum c d = halfSum (a-c) (b-d) := by unfold halfSum; module

private theorem bary_half (v : Face → Point) (i : Face) (x y : Point) :
    bary v i (halfSum x y) = (bary v i x + bary v i y)/2 := by
  have h := bary_sub v i (halfSum x y) x
  rw [show halfSum x y - x = (1/2 : ℝ) • (y-x) by unfold halfSum; module,
    real_inner_smul_right, ← bary_sub] at h
  linarith

private theorem midpoint_marked {v : Face → Point} {a b c d : Face} {x y z X Y Z : Point}
    (h : MarkedTriangle v a b c d x y z) (k : MarkedTriangle v a b c d X Y Z) :
    MarkedTriangle v a b c d (halfSum x X) (halfSum y Y) (halfSum z Z) := by
  have inside {p q} (hp : Inside v p) (hq : Inside v q) : Inside v (halfSum p q) := by
    intro i; rw [bary_half]; exact div_nonneg (add_nonneg (hp i) (hq i)) (by norm_num)
  have face {p q i} (hp : i ∈ faces v p) (hq : i ∈ faces v q) :
      i ∈ faces v (halfSum p q) := by
    rw [mem_faces, bary_half, mem_faces.mp hp, mem_faces.mp hq]; norm_num
  exact ⟨h.four, inside h.insideX k.insideX, inside h.insideY k.insideY,
    inside h.insideZ k.insideZ, face h.xa k.xa, face h.xb k.xb, face h.yc k.yc,
    face h.zd k.zd⟩

private def SideCopy (u w : Point) : Prop := ∃ t : ℝ, 0 ≤ t ∧ w = t • u

private theorem cut_side {u w : Point} (he : ‖u+w‖ = ‖u‖+‖w‖) :
    SideCopy (halfSum u w) u ∧ SideCopy (halfSum u w) w := by
  by_cases hz : halfSum u w = 0
  · have hn : ‖u+w‖ = 0 := by
      have z : (1 / 2 : ℝ) • (u+w) = 0 := hz
      rw [(smul_eq_zero.mp z).resolve_left (by norm_num), norm_zero]
    have hu : ‖u‖ = 0 := by linarith [norm_nonneg w, norm_nonneg u]
    have hw : ‖w‖ = 0 := by linarith [norm_nonneg w, norm_nonneg u]
    exact ⟨⟨0, le_rfl, by simp [norm_eq_zero.mp hu]⟩,
      ⟨0, le_rfl, by simp [norm_eq_zero.mp hw]⟩⟩
  · have hr := sameRay_iff_norm_add.mpr he
    have hu : SameRay ℝ (halfSum u w) u :=
      ((SameRay.refl u).add_left hr.symm).nonneg_smul_left (by norm_num : (0:ℝ) ≤ 1/2)
    have hw : SameRay ℝ (halfSum u w) w :=
      (hr.add_left (SameRay.refl w)).nonneg_smul_left (by norm_num : (0:ℝ) ≤ 1/2)
    exact ⟨(hu.exists_nonneg_left hz).imp fun _ h => ⟨h.1, h.2.symm⟩,
      (hw.exists_nonneg_left hz).imp fun _ h => ⟨h.1, h.2.symm⟩⟩

private theorem perimeter_sides (x y z : Point) :
    trianglePerimeter (x,y,z) = ‖y-x‖ + ‖z-y‖ + ‖x-z‖ := by
  simp only [trianglePerimeter, dist_eq_norm']

private theorem doubled_mid_dist (a b c d : Point) :
    2 * dist (halfSum a b) (halfSum c d) = ‖(c-a)+(d-b)‖ := by
  rw [dist_eq_norm', half_sub, halfSum, norm_smul, Real.norm_eq_abs]
  norm_num; ring

private theorem all_sides_tight {x y z X Y Z : Point}
    (hm : trianglePerimeter (x,y,z) + trianglePerimeter (X,Y,Z) ≤
      2 * trianglePerimeter (halfSum x X,halfSum y Y,halfSum z Z)) :
    ‖(y-x)+(Y-X)‖ = ‖y-x‖+‖Y-X‖ ∧
    ‖(z-y)+(Z-Y)‖ = ‖z-y‖+‖Z-Y‖ ∧
    ‖(x-z)+(X-Z)‖ = ‖x-z‖+‖X-Z‖ := by
  rw [perimeter_sides x, perimeter_sides X] at hm
  change _ ≤ 2 * (dist _ _ + dist _ _ + dist _ _) at hm
  rw [mul_add, mul_add, doubled_mid_dist, doubled_mid_dist, doubled_mid_dist] at hm
  have h₁ := norm_add_le (y-x) (Y-X)
  have h₂ := norm_add_le (z-y) (Z-Y)
  have h₃ := norm_add_le (x-z) (X-Z)
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem hull_inside {v : Face → Point} {t : Triple} (hv : AffineIndependent ℝ v)
    (h : FeasibleTriangle v t) {p : Point} (hp : p ∈ Rigidity.contactSet t) : Inside v p := by
  apply (inside_iff_mem_simplex hv).2
  refine convexHull_min (s := {t.1,t.2.1,t.2.2}) ?_ ?_ hp
  · intro q hq
    rcases (show q = t.1 ∨ q = t.2.1 ∨ q = t.2.2 by simpa using hq) with rfl|rfl|rfl
    · exact (inside_iff_mem_simplex hv).1 h.1
    · exact (inside_iff_mem_simplex hv).1 h.2.1
    · exact (inside_iff_mem_simplex hv).1 h.2.2.1
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]; exact convex_convexHull _ _

private theorem hull_touches {v : Face → Point} {t : Triple} (h : FeasibleTriangle v t)
    (i : Face) : ∃ p ∈ Rigidity.contactSet t, bary v i p = 0 := by
  rcases h.2.2.2.2 i with h|h|h
  · exact ⟨_, subset_convexHull ℝ _ (by simp : t.1 ∈ ({t.1,t.2.1,t.2.2} : Set Point)), mem_faces.mp h⟩
  · exact ⟨_, subset_convexHull ℝ _ (by simp : t.2.1 ∈ ({t.1,t.2.1,t.2.2} : Set Point)), mem_faces.mp h⟩
  · exact ⟨_, subset_convexHull ℝ _ (by simp : t.2.2 ∈ ({t.1,t.2.1,t.2.2} : Set Point)), mem_faces.mp h⟩

/-- Two contact hulls that are translates of each other must coincide. Each
of the four supporting affine coordinates has minimum zero on both hulls. -/
theorem translated_contact_hulls_eq {v : Face → Point} (hv : AffineIndependent ℝ v)
    {p q : Triple} (hp : FeasibleTriangle v p) (hq : FeasibleTriangle v q)
    {d : Point} (hd : (fun x => d + x) '' Rigidity.contactSet p = Rigidity.contactSet q) :
    Rigidity.contactSet p = Rigidity.contactSet q := by
  have offset (i : Face) (x : Point) :
      bary v i (d+x) - bary v i x = ⟪grad v i,d⟫ := by
    simpa using bary_sub v i (d+x) x
  have zero (i : Face) : ⟪grad v i,d⟫ = 0 := by
    obtain ⟨x, hx, ex⟩ := hull_touches hp i
    obtain ⟨y, hy, ey⟩ := hull_touches hq i
    rw [← hd] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    have hx' : d+x ∈ Rigidity.contactSet q := by rw [← hd]; exact Set.mem_image_of_mem _ hx
    have h₁ := hull_inside hv hq hx' i
    have h₂ := hull_inside hv hp hz i
    linarith [offset i x, offset i z]
  have weights : (fun i => bary v i d) = (fun i => bary v i 0) := by
    funext i
    have h := bary_sub v i d 0
    rw [sub_zero, zero] at h
    exact sub_eq_zero.mp h
  have dz := congrArg (Finset.univ.affineCombination ℝ v) weights
  rw [bary_reconstruct hv, bary_reconstruct hv] at dz
  simpa [dz] using hd

private def Translated (p q : Triple) : Prop :=
  ∃ d : Point, (fun x => d + x) '' Rigidity.contactSet p = Rigidity.contactSet q

private theorem shifted (a b c d : Point) :
    (fun x => d+x) '' Rigidity.contactSet (a,b,c) = Rigidity.contactSet (d+a,d+b,d+c) := by
  let F := (AffineEquiv.constVAdd ℝ Point d).toAffineMap
  change F '' convexHull ℝ {a,b,c} = convexHull ℝ {d+a,d+b,d+c}
  rw [F.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  rfl

private theorem two_coordinates {a b c V : Point} {r s : ℝ}
    (hr : b-a = r • V) (hs : c-a = s • V) : Collinear ℝ ({a,b,c} : Set Point) := by
  apply (collinear_iff_of_mem (Set.mem_insert a ({b,c} : Set Point))).2
  refine ⟨V, ?_⟩
  intro x hx
  rcases (show x = a ∨ x = b ∨ x = c by simpa using hx) with rfl|rfl|rfl
  · exact ⟨0, by simp⟩
  · exact ⟨r, (sub_eq_iff_eq_add).1 hr⟩
  · exact ⟨s, (sub_eq_iff_eq_add).1 hs⟩

private theorem invert_coeff {u v : Point} {r s : ℝ} (hr : r ≠ 0)
    (h : r • u = s • v) : u = (r⁻¹ * s) • v := by
  have H := congrArg (fun p : Point => r⁻¹ • p) h
  simpa [smul_smul, hr] using H

private theorem side_coeff_unique {a b c : Point} (h : ¬Collinear ℝ ({a,b,c} : Set Point))
    {r s : ℝ} (he : r • (b-a) = s • (c-a)) : r = 0 ∧ s = 0 := by
  constructor
  · by_contra hn
    exact h (two_coordinates (invert_coeff hn he) (one_smul ℝ (c-a)).symm)
  · by_contra hn
    exact h (two_coordinates (one_smul ℝ (b-a)).symm (invert_coeff hn he.symm))

private theorem translated_genuine {a b c A B C : Point}
    (hg : ¬Collinear ℝ ({a,b,c} : Set Point))
    (h₁ : SideCopy (b-a) (B-A)) (h₂ : SideCopy (c-b) (C-B))
    (h₃ : SideCopy (a-c) (A-C))
    (he : trianglePerimeter (a,b,c) = trianglePerimeter (A,B,C))
    (hp : 0 < trianglePerimeter (a,b,c)) : Translated (a,b,c) (A,B,C) := by
  obtain ⟨r,hr,h₁⟩ := h₁
  obtain ⟨t,ht,h₂⟩ := h₂
  obtain ⟨s,hs,h₃⟩ := h₃
  have h₄ : (r-t) • (b-a) = (s-t) • (c-a) := by
    calc
      (r-t) • (b-a) = r • (b-a) - t • (b-a) := sub_smul _ _ _
      _ = -(s • (a-c)) - t • (c-b) - t • (b-a) := by rw [← h₁, ← h₂, ← h₃]; abel
      _ = (s-t) • (c-a) := by module
  obtain ⟨hrt,hst⟩ := side_coeff_unique hg h₄
  have Er : r = t := sub_eq_zero.mp hrt
  have Es : s = t := sub_eq_zero.mp hst
  subst r; subst s
  have h₅ : trianglePerimeter (A,B,C) = t * trianglePerimeter (a,b,c) := by
    rw [perimeter_sides, perimeter_sides, h₁,h₂,h₃]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; ring
  have et : t = 1 := by
    apply mul_right_cancel₀ (ne_of_gt hp)
    simpa only [one_mul] using h₅.symm.trans he.symm
  subst t
  simp only [one_smul] at h₁ h₂ h₃
  refine ⟨A-a, ?_⟩
  rw [shifted, sub_add_cancel]
  have hB : A-a+b = B := by
    calc A-a+b = (b-a)+A := by abel
         _ = B := by rw [← h₁]; abel
  have hC : A-a+c = C := by
    calc A-a+c = A-(a-c) := by abel
         _ = C := by rw [← h₃]; abel
  rw [hB, hC]

private theorem perimeter_rotate (a b c : Point) :
    trianglePerimeter (b,c,a) = trianglePerimeter (a,b,c) := by
  simp only [trianglePerimeter]; ring

private theorem translated_cyclic {a b c A B C : Point}
    (H : Translated (b,c,a) (B,C,A)) : Translated (a,b,c) (A,B,C) := by
  obtain ⟨d,hd⟩ := H
  exact ⟨d, by
    rw [(Rigidity.SameContactCycle.rotate12 (a,b,c)).contactSet_eq,
      (Rigidity.SameContactCycle.rotate12 (A,B,C)).contactSet_eq]; exact hd⟩

private theorem chord_agrees {a b c A B C : Point} (hw : Wbtw ℝ a b c)
    (h₁ : SideCopy (b-a) (B-A)) (h₂ : SideCopy (c-b) (C-B))
    (h₃ : SideCopy (a-c) (A-C))
    (he : trianglePerimeter (a,b,c) = trianglePerimeter (A,B,C)) :
    b ∈ segment ℝ a c ∧ B ∈ segment ℝ A C ∧ a-c = A-C := by
  obtain ⟨r,hr,h₁⟩ := h₁
  obtain ⟨t,ht,h₂⟩ := h₂
  obtain ⟨s,hs,h₃⟩ := h₃
  have hmid : b ∈ segment ℝ a c := mem_segment_iff_wbtw.mpr hw
  have hdir := mem_segment_iff_sameRay.mp hmid
  have hMID : B ∈ segment ℝ A C := by
    apply mem_segment_iff_sameRay.mpr
    rw [h₁,h₂]
    exact (hdir.nonneg_smul_left hr).nonneg_smul_right ht
  have dist1 : dist a b + dist b c = dist a c := dist_add_dist_eq_iff.mpr hw
  have dist2 : dist A B + dist B C = dist A C :=
    dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hMID)
  have en : ‖a-c‖ = ‖A-C‖ := by
    have he' : dist a b + dist b c + dist c a = dist A B + dist B C + dist C A := by
      simpa only [trianglePerimeter] using he
    have hac : dist a c = dist A C := by
      linarith only [he', dist1, dist2, dist_comm c a, dist_comm C A]
    simpa only [dist_eq_norm] using hac
  have dir : SameRay ℝ (a-c) (A-C) := by
    rw [h₃]
    exact SameRay.sameRay_nonneg_smul_right _ hs
  exact ⟨hmid, hMID, dir.eq_of_norm_eq en⟩

private theorem translated_of_chord {a b c A B C : Point} (hmid : b ∈ segment ℝ a c)
    (hMID : B ∈ segment ℝ A C) (e : a-c = A-C) : Translated (a,b,c) (A,B,C) := by
  have hC : A-a+c = C := by
    calc A-a+c = A-(a-c) := by abel
         _ = C := by rw [e]; abel
  refine ⟨A-a, ?_⟩
  rw [(Rigidity.contactSet_retraced hmid).2, (Rigidity.contactSet_retraced hMID).2, segment_translate_image,
    sub_add_cancel, hC]

private theorem translated_between {a b c A B C : Point} (hw : Wbtw ℝ a b c)
    (h₁ : SideCopy (b-a) (B-A)) (h₂ : SideCopy (c-b) (C-B))
    (h₃ : SideCopy (a-c) (A-C))
    (he : trianglePerimeter (a,b,c) = trianglePerimeter (A,B,C)) :
    Translated (a,b,c) (A,B,C) := by
  obtain ⟨hmid, hMID, e⟩ := chord_agrees hw h₁ h₂ h₃ he
  exact translated_of_chord hmid hMID e

private theorem translated_of_sideCopies {a b c A B C : Point}
    (h₁ : SideCopy (b-a) (B-A)) (h₂ : SideCopy (c-b) (C-B))
    (h₃ : SideCopy (a-c) (A-C))
    (he : trianglePerimeter (a,b,c) = trianglePerimeter (A,B,C))
    (hp : 0 < trianglePerimeter (a,b,c)) : Translated (a,b,c) (A,B,C) := by
  by_cases H : Collinear ℝ ({a,b,c} : Set Point)
  · rcases H.wbtw_or_wbtw_or_wbtw with hw|hw|hw
    · exact translated_between hw h₁ h₂ h₃ he
    · apply translated_cyclic
      exact translated_between hw h₂ h₃ h₁
        ((perimeter_rotate _ _ _).trans (he.trans (perimeter_rotate _ _ _).symm))
    · apply translated_cyclic
      apply translated_cyclic
      apply translated_between hw h₃ h₁ h₂
      simpa only [trianglePerimeter] using
        (show dist c a + dist a b + dist b c = dist C A + dist A B + dist B C from by
          dsimp only [trianglePerimeter] at he; linarith)
  · exact translated_genuine H h₁ h₂ h₃ he hp

/-- On a specified chart the minimizing contact *set* is unique. This
includes collinear cycles with a redundant marked foot. -/
theorem contactSet_eq_of_marked_least {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (hab : ActiveEdge v a b) {x y z X Y Z : Point}
    (h : MarkedTriangle v a b c d x y z) (k : MarkedTriangle v a b c d X Y Z)
    {L : ℝ} (hL : trianglePerimeter (x,y,z) = L) (kL : trianglePerimeter (X,Y,Z) = L)
    (hm : ∀ t, FeasibleTriangle v t → L ≤ trianglePerimeter t) :
    Rigidity.contactSet (x,y,z) = Rigidity.contactSet (X,Y,Z) := by
  have feas {p q r} (g : MarkedTriangle v a b c d p q r) : FeasibleTriangle v (p,q,r) :=
    feasible_of_faces g.four _ _ _ hab g.insideX g.insideY g.insideZ g.xa g.xb g.yc g.zd
  have md := feas (midpoint_marked h k)
  have lb := hm _ md
  have lo : trianglePerimeter (x,y,z) + trianglePerimeter (X,Y,Z) ≤
      2 * trianglePerimeter (halfSum x X,halfSum y Y,halfSum z Z) := by
    rw [hL,kL]; linarith only [lb]
  obtain ⟨ha,hb,hc⟩ := all_sides_tight lo
  have em : trianglePerimeter (halfSum x X,halfSum y Y,halfSum z Z) = L := by
    have hx := (perimeter_sides x y z).symm.trans hL
    have hX := (perimeter_sides X Y Z).symm.trans kL
    change dist _ _ + dist _ _ + dist _ _ = L
    linarith only [doubled_mid_dist x X y Y, doubled_mid_dist y Y z Z,
      doubled_mid_dist z Z x X, ha, hb, hc, hx,hX]
  obtain ⟨ha₁,ha₂⟩ := cut_side ha
  obtain ⟨hb₁,hb₂⟩ := cut_side hb
  obtain ⟨hc₁,hc₂⟩ := cut_side hc
  rw [← half_sub] at ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have pos := trianglePerimeter_pos md
  obtain ⟨_, ep⟩ := translated_of_sideCopies ha₁ hb₁ hc₁ (em.trans hL.symm) pos
  obtain ⟨_, eq⟩ := translated_of_sideCopies ha₂ hb₂ hc₂ (em.trans kL.symm) pos
  exact (translated_contact_hulls_eq hv md (feas h) ep).symm.trans
    (translated_contact_hulls_eq hv md (feas k) eq)

/-- An unordered pair of distinct faces, represented in increasing order. -/
abbrev UnorderedFaceEdge := {p : Face × Face // p.1 < p.2}

/-- A globally least contact set has a marked representative on this edge. -/
def CarriedByEdge (v : Face → Point) (L : ℝ) (e : UnorderedFaceEdge) (S : Set Point) : Prop :=
  ∃ (c d : Face) (x y z : Point), ActiveEdge v e.val.1 e.val.2 ∧
    MarkedTriangle v e.val.1 e.val.2 c d x y z ∧ Rigidity.contactSet (x,y,z) = S ∧
    trianglePerimeter (x,y,z) = L ∧ ∀ t, FeasibleTriangle v t → L ≤ trianglePerimeter t

theorem exists_edge_carrier {v : Face → Point} {L : ℝ} {S : Set Point}
    (hS : Rigidity.MinimizingContactSet v L S) : ∃ e, CarriedByEdge v L e S := by
  obtain ⟨a,b,c,d,x,y,z,hab,mark,hS,hp,hl⟩ := minimizingContactSet_iff_marked.mp hS
  rcases lt_or_gt_of_ne hab.1 with h|h
  · exact ⟨⟨(a,b),h⟩, c,d,x,y,z,hab,mark,hS,hp,hl⟩
  · have hba : ActiveEdge v b a := ⟨hab.1.symm, fun e => hab.2 (by
        rw [dihedral_comm v a b]; exact e)⟩
    exact ⟨⟨(b,a),h⟩, c,d,x,y,z,hba,ProductEndpoint.MarkedTriangle.swapMark mark,hS,hp,hl⟩

/-- Mirror order is immaterial. An unordered active edge carries at most one
globally least contact hull, although the same hull may have several carriers. -/
theorem carriedByEdge_unique {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} {e : UnorderedFaceEdge} {S T : Set Point}
    (hs : CarriedByEdge v L e S) (ht : CarriedByEdge v L e T) : S = T := by
  obtain ⟨c,d,x,y,z,hab,mark,rfl,hp,hl⟩ := hs
  obtain ⟨c',d',X,Y,Z,_,mark',rfl,hp',_⟩ := ht
  rcases ProductEndpoint.Four.complement_eq_or_swap mark.four mark'.four with
    ⟨hc,hd⟩ | ⟨hc,hd⟩
  · subst c'; subst d'
    exact contactSet_eq_of_marked_least hv hab mark mark' hp hp' hl
  · subst d'; subst c'
    refine (contactSet_eq_of_marked_least hv hab mark
      (ProductEndpoint.MarkedTriangle.swapMirrors mark') hp
      ((ProductEndpoint.trianglePerimeter_mirror_swap (X,Y,Z)).trans hp') hl).trans ?_
    exact (Rigidity.SameContactCycle.flip (X,Y,Z)).contactSet_eq.symm

/-- There are six unordered face pairs of a tetrahedron. -/
theorem card_unorderedFaceEdge : Fintype.card UnorderedFaceEdge = 6 := by decide

/-- Choosing any carrier for each minimizing hull gives an injection into the
six edges; no disjointness of different edge charts is required. -/
def contactCarrierEmbedding {v : Face → Point} (hv : AffineIndependent ℝ v) (L : ℝ) :
    {S : Set Point // Rigidity.MinimizingContactSet v L S} ↪ UnorderedFaceEdge where
  toFun S := Classical.choose (exists_edge_carrier S.property)
  inj' := by
    intro S T e
    have hS := Classical.choose_spec (exists_edge_carrier S.property)
    have hT := Classical.choose_spec (exists_edge_carrier T.property)
    change Classical.choose (exists_edge_carrier S.property) =
      Classical.choose (exists_edge_carrier T.property) at e
    rw [e] at hS
    exact Subtype.ext (carriedByEdge_unique hv hS hT)

/-- The family of minimizing hulls is finite with cardinality at most
six, also when the active family is empty. -/
theorem minimizing_hulls_at_most_six {v : Face → Point} (hv : AffineIndependent ℝ v) (L : ℝ) :
    Finite {S : Set Point // Rigidity.MinimizingContactSet v L S} ∧
      Nat.card {S : Set Point // Rigidity.MinimizingContactSet v L S} ≤ 6 := by
  let f := contactCarrierEmbedding hv L
  let : Finite {S : Set Point // Rigidity.MinimizingContactSet v L S} := Finite.of_injective f f.injective
  let := Fintype.ofFinite {S : Set Point // Rigidity.MinimizingContactSet v L S}
  exact ⟨inferInstance, by
    rw [Nat.card_eq_fintype_card, ← card_unorderedFaceEdge]
    exact Fintype.card_le_of_injective f f.injective⟩

end HearingTetrahedra.Wave.FirstArrival
