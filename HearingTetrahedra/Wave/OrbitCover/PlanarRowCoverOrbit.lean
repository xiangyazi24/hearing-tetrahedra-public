import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverOpen
import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverCensus

/-!
# The two directed orbits of a planar row

The hinge certificate of a planar contact hull gives the reflection conditions of the triangle
in either orientation. With the census hulls this shows that the carrier of a planar row
consists of the time shifts of a ray and of its reverse.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {a b c d : Face} {X Y Z P Q : Point} {L : ℝ}

/-- The same planar triangle traversed in the opposite direction. -/
theorem PlanarLoop.reverse (H : PlanarLoop v a b c d X P Q L) :
    PlanarLoop v a b d c X Q P L := by
  have flip : ∀ x y : Point, unitFlight y x = -unitFlight x y := fun x y => by
    rw [unitFlight, unitFlight, ← neg_sub y x, NormedSpace.normalize_neg]
  have neg : ∀ w x y x' y' : Point, ⟪w, unitFlight x y⟫ = ⟪w, unitFlight x' y'⟫ →
      ⟪w, unitFlight y' x'⟫ = ⟪w, unitFlight y x⟫ := fun w x y x' y' h => by
    rw [flip x' y', flip x y, inner_neg_right, inner_neg_right, h]
  exact
    { independent := H.independent
      four := ⟨H.four.ab, H.four.ad, H.four.ac, H.four.bd, H.four.bc, H.four.cd.symm⟩
      active := H.active
      X_a := H.X_a
      X_b := H.X_b
      X_c := H.X_d
      X_d := H.X_c
      P_a := H.Q_a
      P_b := H.Q_b
      P_c := H.Q_d
      P_d := H.Q_c
      Q_a := H.P_a
      Q_b := H.P_b
      Q_c := H.P_d
      Q_d := H.P_c
      right_c := H.right_d
      right_d := H.right_c
      turn_X := fun w ha hb => neg w _ _ _ _ (H.turn_X w ha hb)
      turn_P := fun w ha hd => neg w _ _ _ _ (H.turn_Q w ha hd)
      turn_Q := fun w ha hc => neg w _ _ _ _ (H.turn_P w ha hc)
      perimeter := by
        rw [← H.perimeter, dist_comm X Q, dist_comm Q P, dist_comm P X]
        ring }

/-- The hinge certificate gives the planar loop in its own orientation. -/
theorem planarLoop_of_certificate (C : PlanarHingeCertificate v a b c d X Y Z)
    (per : trianglePerimeter (X, Y, Z) = L) : PlanarLoop v a b c d X Y Z L := by
  have f := C.four
  have inX : Inside v X := C.billiard.inside X (by simp)
  have inY : Inside v Y := C.billiard.inside Y (by simp)
  have inZ : Inside v Z := C.billiard.inside Z (by simp)
  have zero : ∀ (W : Point) (m n : Face), faces v W = {m, n} →
      bary v m W = 0 ∧ bary v n W = 0 := fun W m n h =>
    ⟨mem_faces.mp (by rw [h]; simp), mem_faces.mp (by rw [h]; simp)⟩
  have off : ∀ (W : Point) (m n r : Face), faces v W = {m, n} → Inside v W → r ≠ m → r ≠ n →
      0 < bary v r W := by
    intro W m n r h hin hm hn
    refine lt_of_le_of_ne (hin r) fun e => ?_
    have : r ∈ faces v W := mem_faces.mpr e.symm
    rw [h, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hm hn
  have right : ∀ m : Face, dihedral v a m = Real.pi / 2 → ⟪grad v a, grad v m⟫ = 0 := by
    intro m h
    have h' := cos_dihedral_grad C.hv a m
    rw [h, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · exact neg_eq_zero.mp h'
    · exact absurd h' (mul_ne_zero
        (norm_ne_zero_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero C.hv a))
        (norm_ne_zero_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero C.hv m)))
  have two : ∀ (W : Point) (m n : Face) (w : Point), faces v W = {m, n} →
      ⟪grad v m, w⟫ = 0 → ⟪grad v n, w⟫ = 0 → ∀ i ∈ faces v W, ⟪grad v i, w⟫ = 0 := by
    intro W m n w h hm hn i hi
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    exacts [hm, hn]
  exact
    { independent := C.hv
      four := f
      active := C.active
      X_a := (zero X a b C.faces_X).1
      X_b := (zero X a b C.faces_X).2
      X_c := off X a b c C.faces_X inX f.ac.symm f.bc.symm
      X_d := off X a b d C.faces_X inX f.ad.symm f.bd.symm
      P_a := (zero Y a c C.faces_Y).1
      P_b := off Y a c b C.faces_Y inY f.ab.symm f.bc
      P_c := (zero Y a c C.faces_Y).2
      P_d := off Y a c d C.faces_Y inY f.ad.symm f.cd.symm
      Q_a := (zero Z a d C.faces_Z).1
      Q_b := off Z a d b C.faces_Z inZ f.ab.symm f.bd
      Q_c := off Z a d c C.faces_Z inZ f.ac.symm f.cd
      Q_d := (zero Z a d C.faces_Z).2
      right_c := right c C.right_ac
      right_d := right d C.right_ad
      turn_X := fun w ha hb =>
        C.billiard.stationary (x := X) (y := Y) (l := [Z]) ⟨0, rfl⟩ w
          (two X a b w C.faces_X ha hb)
      turn_P := fun w ha hc =>
        C.billiard.stationary (x := Y) (y := Z) (l := [X]) ⟨1, rfl⟩ w
          (two Y a c w C.faces_Y ha hc)
      turn_Q := fun w ha hd =>
        C.billiard.stationary (x := Z) (y := X) (l := [Y]) ⟨2, rfl⟩ w
          (two Z a d w C.faces_Z ha hd)
      perimeter := per }

end HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

open OrbitCover

/-- The carrier of a planar row consists of the time shifts of a ray and of the
reverse ray. -/
theorem planarOrbitCover : PlanarOrbitCover := by
  refine planarOrbitCover_of_open_edge planarCensusHull
    (fun _ _ _ hz s => periodicRay_shiftPath hz s)
    (fun _ _ _ hz => periodicRay_reversePath hz) ?_
  intro v a b c d X Y Z C L y P Q hy hPQ per order
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (planarLoop_of_certificate C per).openEdge hy order
  · have per' : trianglePerimeter (X, Q, P) = L := by
      rw [← per]
      simp only [trianglePerimeter]
      rw [dist_comm X Q, dist_comm Q P, dist_comm P X]
      ring
    exact (planarLoop_of_certificate C per').reverse.openEdge hy order

end HearingTetrahedra.Wave.RowEvaluation
