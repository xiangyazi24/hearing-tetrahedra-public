import HearingTetrahedra.Wave.OrbitCover.AltitudeCensus
import HearingTetrahedra.Wave.OrbitCover.AltitudeStraightWindows
import HearingTetrahedra.Wave.RowEvaluation.VertexImageAltitudeDirected
import HearingTetrahedra.Wave.OrbitCover.OpticalBandParity
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.RowEvaluation.OpticalSectionStatements

/-! # The straight cover of an altitude carrier

A carrier of an altitude row is a single orbit which carries the apex row only, or one straight
band, parametrized by the transverse arclength: from the apex row to a tied perpendicular row if
there is one width tie, and from one tied perpendicular row to the other if there are two ties.
With two ties the altitude is an image vertex and carries no row. The members retrace
themselves. -/

noncomputable section

open Set Function
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open ProductEndpoint HearingTetrahedra.ActiveRow
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

open ProductChart

variable {v : Fin 4 → Point} {L : ℝ}

/-- The data of an altitude band: one family of retraced rays, parametrized by the transverse
arclength, with a row at each end and possibly the apex row in the middle. -/
structure AltitudeStraightData {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ}
    (rows : Fin n → PhysicalRow v hv L hL) (K : Set Path) (carried : Finset (Fin n))
    (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n) (middle : Option (Fin n)) : Prop where
  /-- The members are straight and parallel. -/
  band : StraightBand v x width
  /-- At each end the end member runs into an edge, and the straight windows lie just before. -/
  incoming : ∀ b : Bool, ∃ (n : Point) (tA ξ₀ : ℝ), IncomingWindow v x width b 0 n tA ξ₀
  /-- The band is a directed band: Cartesian coordinates, image law, odd holonomy. -/
  directed : DirectedBand (ι := Fin 1) v L width (fun _ => x)
  /-- The points of the members between the ends. -/
  regular : ∀ s ∈ Ioo 0 width, ∀ t, ¬ ActiveContact v (x s t) ∧ HasChart v (x s t) ∧
    (∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
      0 < R ∧ GroupBall v (x s t) R J I e) ∧
    ((contactFaces v (x s t)).card ≤ 2 ∨ s = width / 2 ∧ ∃ m, x s t = v m)
  /-- The family is continuous. -/
  continuous : ContinuousOn x (Icc 0 width)
  /-- The carrier is the union of the orbits of the members. -/
  union : K = ⋃ s ∈ Icc 0 width, range (timeShift (x s))
  /-- Different members have different orbits. -/
  injective : ∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width, x t ∈ range (timeShift (x s)) → s = t
  /-- The members retrace themselves. -/
  retraces : ∀ s ∈ Icc 0 width, ∀ t, x s (-t) = x s t
  /-- The period is primitive. -/
  primitive : ∀ s ∈ Icc 0 width, ∀ c, timeShift (x s) c = x s → ∃ k : ℤ, c = (k : ℝ) * L
  /-- The carried rows are the end rows and the middle row. -/
  carried_eq : carried = {endRow false, endRow true} ∪ middle.toFinset
  /-- The two end rows differ. -/
  ne : endRow false ≠ endRow true
  /-- The member at each end traces the contact set of its row. -/
  carries : ∀ b : Bool, Carries v L (range (timeShift (x (if b then width else 0))))
    (rows (endRow b)).contact
  /-- The end at `0` is the apex row or a tied perpendicular row. -/
  bottom : (rows (endRow false)).row.owner = .apex ∧ middle = none ∨
    TiedPerpendicular (rows (endRow false)).row
  /-- The end at `width` is a tied perpendicular row. -/
  top : TiedPerpendicular (rows (endRow true)).row
  /-- A middle row is the apex row, carried by the middle member. -/
  middle_spec : ∀ a ∈ middle, (rows a).row.owner = .apex ∧ a ≠ endRow false ∧ a ≠ endRow true ∧
    Carries v L (range (timeShift (x (width / 2)))) (rows a).contact

section chart

variable {A : MinimumAltitudeChart v} {G : ProductGeometry A.vertices}

/-- A member traces the contact set of a row which is its chord. -/
theorem carries_member (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL} {r : ℝ} (hr : Occurs A G r)
    {i : Fin n} (hi : OnSegment A G r (rows i).contact) :
    Carries v L (range (timeShift (altitudePath A G r))) (rows i).contact := by
  obtain ⟨ends, act0⟩ := hr
  have hcs := A.scale_pos
  have hcorner : ∃ τ : ℝ, (τ = 0 ∨ τ = 1) ∧ ∃ a b, ActiveEdge A.vertices a b ∧
      bary A.vertices a (path G r τ) = 0 ∧ bary A.vertices b (path G r τ) = 0 := by
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have ends' := ends
    rcases ends with h | ⟨h, t⟩ | ⟨h, t⟩
    · have e := zeros G ends'.mem_params o
      refine ⟨1, Or.inr rfl, _, _, act0 h, e.2.2.1.mpr ?_, e.2.2.2.mpr ?_⟩
      · rw [h, min_self, add_zero]
      · rw [h, max_self, sub_zero]
    · have e := zeros G ends'.mem_params z
      refine ⟨0, Or.inl rfl, _, _, active_tied G t, e.1.mpr rfl, e.2.2.2.mpr ?_⟩
      rw [h, max_eq_left zero_le_one, sub_self]
    · have e := zeros G ends'.mem_params z
      have act := active_tied G.swapPlanar (by rwa [pairing_swap])
      refine ⟨0, Or.inl rfl, _, _, act, e.1.mpr rfl, e.2.2.1.mpr ?_⟩
      rw [h, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
      ring
  obtain ⟨τ, hτ, a, b, act, ha, hb⟩ := hcorner
  set X := path G r τ with hX
  set Y := path G r (1 - τ) with hY
  have inside (u : ℝ) : Inside A.vertices (path G r u) := (reflects G ends.mem_params u).1
  have dXY : dist X Y = 1 := by
    rcases hτ with h | h <;> rw [hX, hY, h]
    · rw [sub_zero]
      exact dist_end G ends
    · rw [sub_self, dist_comm]
      exact dist_end G ends
  have cov (m : Face) : bary A.vertices m X = 0 ∨ bary A.vertices m Y = 0 := by
    rcases hτ with h | h <;> rw [hX, hY, h]
    · rw [sub_zero]
      exact end_cover G ends m
    · rw [sub_self]
      exact (end_cover G ends m).symm
  set q : Triple := (A.scale⁻¹ • X, A.scale⁻¹ • Y, A.scale⁻¹ • Y) with hq
  have back (x : Point) : A.scale • A.scale⁻¹ • x = x := by
    rw [smul_smul, mul_inv_cancel₀ hcs.ne', one_smul]
  have val (m : Face) (x : Point) : bary v (A.perm m) (A.scale⁻¹ • x) = bary A.vertices m x := by
    rw [← chart_bary A hv, back]
  have ins (u : ℝ) : Inside v (A.scale⁻¹ • path G r u) := fun m => by
    have h := val (A.perm.symm m) (path G r u)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact inside u _
  have face (m : Face) (x : Point) (h : bary A.vertices m x = 0) :
      A.perm m ∈ faces v (A.scale⁻¹ • x) := mem_faces.mpr ((val m x).trans h)
  have dih (m m' : Face) : dihedral A.vertices m m' = dihedral v (A.perm m) (A.perm m') := by
    change dihedral ((A.scale • v) ∘ A.perm) m m' = _
    rw [dihedral_permute _ (affineIndependent_smul v hv A.scale_pos),
      dihedral_smul v hv A.scale_pos]
  have act' : ActiveEdge v (A.perm a) (A.perm b) := by
    simpa only [ActiveEdge, dih, ne_eq, A.perm.injective.eq_iff] using act
  have feas : FeasibleTriangle v q := by
    refine ⟨ins τ, ins (1 - τ), ins (1 - τ),
      ⟨A.perm a, A.perm b, act', face a X ha, face b X hb⟩, fun m => ?_⟩
    have h := cov (A.perm.symm m)
    rcases h with h | h
    · have := face _ _ h
      rw [Equiv.apply_symm_apply] at this
      exact Or.inl this
    · have := face _ _ h
      rw [Equiv.apply_symm_apply] at this
      exact Or.inr (Or.inl this)
  have hLc : A.scale⁻¹ * 2 = L := by
    rw [← hA, ← mul_assoc, inv_mul_cancel₀ hcs.ne', one_mul]
  have per : trianglePerimeter q = L := by
    have h1 : dist (A.scale⁻¹ • X) (A.scale⁻¹ • Y) = A.scale⁻¹ := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hcs.le), dXY, mul_one]
    rw [trianglePerimeter, hq]
    dsimp only
    rw [dist_self, add_zero, dist_comm (A.scale⁻¹ • Y), h1, ← hLc]
    ring
  have seg : convexHull ℝ {X, Y, Y} = segment ℝ (path G r 0) (path G r 1) := by
    rw [pair_eq_singleton, convexHull_pair]
    rcases hτ with h | h <;> rw [hX, hY, h]
    · rw [sub_zero]
    · rw [sub_self, segment_symm]
  have hcontact : contactSet q = (rows i).contact := by
    refine (smul_right_injective Point hcs.ne').image_injective (Eq.trans ?_ hi.symm)
    have h := (LinearMap.lsmul ℝ Point A.scale).image_convexHull
      {q.1, q.2.1, q.2.2}
    simp only [image_insert_eq, image_singleton, LinearMap.lsmul_apply] at h
    refine h.trans ?_
    rw [hq]
    dsimp only
    rw [back, back]
    exact seg
  have time (u : ℝ) : altitudePath A G r (u / A.scale) = A.scale⁻¹ • path G r u := by
    rw [altitudePath_apply, mul_div_cancel₀ _ hcs.ne']
  have far : path G r (τ + 1) = Y := by
    rw [hY]
    rcases hτ with h | h
    · rw [h, zero_add, sub_zero]
    · rw [h, sub_self, show (1 : ℝ) + 1 = 0 + 2 by norm_num]
      exact path_periodic G r 0
  have le1 : τ / A.scale ≤ (τ + 1) / A.scale :=
    div_le_div_of_nonneg_right (by linarith) hcs.le
  have le2 : (τ + 1) / A.scale ≤ τ / A.scale + L := by
    rw [← hLc, inv_mul_eq_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hcs.le
  refine ⟨q, hcontact, feas, per, altitudePath A G r, ⟨0, ?_⟩, τ / A.scale, (τ + 1) / A.scale,
    (τ + 1) / A.scale, le1, le_rfl, le2, time τ, ?_, ?_⟩
  · ext1 t
    rw [timeShift_apply, add_zero]
  · rw [time, far]
  · rw [time, far]

/-- With two width ties the two planar faces meet at the angle `π / 3`. -/
theorem planar_dihedral_of_two_ties (hj : sqJ G = 2 * pairing G) (hk : sqK G = 2 * pairing G) :
    dihedral A.vertices G.j.succ G.k.succ = Real.pi / 3 := by
  have hX := (coneForm G).X_pos
  have ne : G.j.succ ≠ G.k.succ := (Fin.succ_injective _).ne G.hjk
  have hnorm : ‖altitudeNormals A.vertices G.j‖ = ‖altitudeNormals A.vertices G.k‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    change sqJ G = sqK G
    rw [hj, hk]
  have hmul : ‖altitudeNormals A.vertices G.j‖ * ‖altitudeNormals A.vertices G.k‖ =
      2 * pairing G := by
    rw [← hnorm, ← sq]
    exact hj
  have hcos : Real.cos (dihedral A.vertices G.j.succ G.k.succ) = 1 / 2 := by
    rw [cos_dihedral_grad G.independent]
    change -⟪altitudeNormals A.vertices G.j, altitudeNormals A.vertices G.k⟫ /
      (‖altitudeNormals A.vertices G.j‖ * ‖altitudeNormals A.vertices G.k‖) = _
    rw [hmul, inner_jk, neg_neg]
    field_simp
  have hmem := TetraGram.dihedral_mem_Ioo A.vertices G.independent _ _ ne
  refine Real.injOn_cos ⟨hmem.1.le, hmem.2.le⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [hcos, Real.cos_pi_div_three]

/-- **With two width ties the planar faces do not form an active edge.** So no row is carried at
the altitude, which is an image vertex of the carrier. -/
theorem not_active_of_two_ties (hj : sqJ G = 2 * pairing G) (hk : sqK G = 2 * pairing G) :
    ¬ ActiveEdge A.vertices G.j.succ G.k.succ := fun h =>
  h.2 ⟨3, by norm_num, by rw [planar_dihedral_of_two_ties hj hk]; norm_num⟩

/-- **The straight band of a segment of the altitude family.** The parameter runs from `lo`
over the arclength `width`. -/
theorem straightBand_altitude (hv : AffineIndependent ℝ v) {lo width : ℝ} (hw : 0 < width)
    (hpar : ∀ s ∈ Icc 0 width, lo + s * A.scale / ‖drift G‖ ∈ params G) :
    StraightBand v (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) width := by
  have hcs := A.scale_pos
  have hW : 0 < ‖drift G‖ := norm_pos_iff.mpr (drift_ne_zero G)
  set W := ‖drift G‖ with hWd
  refine ⟨hw, fun s₀ hs₀ => ?_⟩
  obtain ⟨a, b, e, hab, he, horth, htr⟩ := exists_local_translates G (hpar s₀ hs₀)
  rw [← hWd] at he
  have val (p t : ℝ) : altitudePath A G p t = A.scale⁻¹ • path G p (A.scale * t) :=
    altitudePath_apply A G p t
  have h1 : A.scale * (a / A.scale) = a := mul_div_cancel₀ _ hcs.ne'
  have h2 : A.scale * (a / A.scale + (b - a) / A.scale) = b := by
    rw [mul_add, h1, mul_div_cancel₀ _ hcs.ne', add_sub_cancel]
  refine ⟨W⁻¹ • e, a / A.scale, (b - a) / A.scale, W / (8 * A.scale), ?_,
    div_pos (sub_pos.mpr hab) hcs, div_pos hW (by positivity), ?_, fun s hs hd t ht => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hW.le, he, inv_mul_cancel₀ hW.ne']
  · rw [val, val, h1, h2, ← smul_sub, real_inner_smul_left, real_inner_smul_right, horth,
      mul_zero, mul_zero]
  have hu : A.scale * t ∈ Icc a b := by
    have h3 := mul_le_mul_of_nonneg_left ht.1 hcs.le
    have h4 := mul_le_mul_of_nonneg_left ht.2 hcs.le
    rw [h1] at h3
    rw [h2] at h4
    exact ⟨h3, h4⟩
  have hdiff : lo + s * A.scale / W - (lo + s₀ * A.scale / W) = (s - s₀) * (A.scale / W) := by
    ring
  have hclose : |lo + s * A.scale / W - (lo + s₀ * A.scale / W)| ≤ 1 / 8 := by
    rw [hdiff, abs_mul, abs_of_pos (div_pos hcs hW)]
    refine (mul_le_mul_of_nonneg_right hd (div_pos hcs hW).le).trans (le_of_eq ?_)
    field_simp
  obtain ⟨heq, hin⟩ := htr _ (hpar s hs) hclose _ hu
  refine ⟨?_, (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr fun m => ?_⟩
  · rw [val, val, heq, smul_add, hdiff, smul_smul, smul_smul]
    congr 2
    field_simp
  · have h3 := chart_bary A hv (A.perm.symm m) (altitudePath A G (lo + s * A.scale / W) t)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3, val, smul_smul, mul_inv_cancel₀ hcs.ne', one_smul]
    exact hin _

/-- Members with different parameters in the family have different orbits. -/
theorem param_eq_of_mem_orbit {r r' : ℝ} (hr : r ∈ params G) (hr' : r' ∈ params G)
    (h : altitudePath A G r' ∈ range (timeShift (altitudePath A G r))) : r = r' := by
  have hcs := A.scale_pos
  obtain ⟨d, hd⟩ := h
  have h1 : path G r (A.scale * d) = path G r' 0 := by
    have h2 := congrArg (fun z : Path => z 0) hd
    simp only [timeShift_apply, altitudePath_apply, zero_add, mul_zero] at h2
    exact smul_right_injective Point (inv_ne_zero hcs.ne') h2
  have h0 : foldTime 0 = 0 := foldTime_eq ⟨le_rfl, zero_le_one⟩
  have h3 : foldTime (A.scale * d) = 0 := by
    have h4 := inner_path_axis G r (A.scale * d)
    rw [h1, inner_path_axis, h0] at h4
    have h5 := mul_right_cancel₀ G.scale_pos.ne' h4
    linarith
  have habs (p : ℝ) (hp : p ∈ params G) : |p| ≤ 1 - 0 := by
    rw [sub_zero, abs_le]
    rcases hp with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
      exact ⟨by norm_num, zero_le_one⟩
    · exact ⟨by linarith [h.1], h.2⟩
    · exact ⟨h.1, by linarith [h.2]⟩
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h6 : path G r (A.scale * d) = path G r 0 := by
    rw [path_apply, path_apply, h3, h0]
  rw [h6, path_first G z (habs r hr), path_first G z (habs r' hr')] at h1
  have h7 : r • drift G = r' • drift G := by
    simpa only [zero_smul, sub_zero, add_right_inj] using h1
  exact smul_left_injective ℝ (drift_ne_zero G) h7

/-- The band of a parameter segment is a directed band. -/
private theorem directed_of (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    {lo len width : ℝ} (hlen : 0 < len) (hsub : Icc lo (lo + len) ⊆ params G) (hw : 0 < width)
    (hend : lo + width * A.scale / ‖drift G‖ = lo + len) {x : ℝ → Path}
    (hx : ∀ s, x s = altitudePath A G (lo + s * A.scale / ‖drift G‖)) :
    DirectedBand (ι := Fin 1) v L width (fun _ => x) := by
  have hc := A.scale_pos
  have hW : 0 < ‖drift G‖ := norm_pos_iff.mpr (drift_ne_zero G)
  have h := directedBand_altitude (A := A) (G := G) hv hL hA (show lo < lo + len by linarith) hsub
  have hwidth : ‖drift G‖ / A.scale * (lo + len - lo) = width := by
    have h1 := add_left_cancel hend
    rw [add_sub_cancel_left, ← h1]
    field_simp
  have hfam : (fun _ : Fin 1 => fun s => altitudePath A G (lo + s / (‖drift G‖ / A.scale))) =
      fun _ => x := by
    funext _ s
    rw [hx, div_div_eq_mul_div]
  rwa [hwidth, hfam] at h

/-- The points of the members between the ends of a parameter segment. -/
private theorem regular_of (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2)
    {lo len width : ℝ} (hsub : Icc lo (lo + len) ⊆ params G) (hlo : -1 ≤ lo)
    (hhi : lo + len ≤ 1)
    (hend : lo + width * A.scale / ‖drift G‖ = lo + len) {x : ℝ → Path}
    (hx : ∀ s, x s = altitudePath A G (lo + s * A.scale / ‖drift G‖))
    (ties : ∀ s ∈ Ioo 0 width, lo + s * A.scale / ‖drift G‖ = 0 →
      sqJ G = 2 * pairing G ∧ sqK G = 2 * pairing G)
    (half : ∀ s ∈ Ioo 0 width, lo + s * A.scale / ‖drift G‖ = 0 → s = width / 2) :
    ∀ s ∈ Ioo 0 width, ∀ t, ¬ ActiveContact v (x s t) ∧ HasChart v (x s t) ∧
      (∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (x s t) R J I e) ∧
      ((contactFaces v (x s t)).card ≤ 2 ∨ s = width / 2 ∧ ∃ m, x s t = v m) := by
  intro s hs t
  have hc := A.scale_pos
  have hW : 0 < ‖drift G‖ := norm_pos_iff.mpr (drift_ne_zero G)
  have h0 : 0 < s * A.scale / ‖drift G‖ := div_pos (mul_pos hs.1 hc) hW
  have h1 : s * A.scale / ‖drift G‖ < len := by
    rw [← add_left_cancel hend]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hs.2 hc) hW
  have hp : lo + s * A.scale / ‖drift G‖ ∈ params G := hsub ⟨by linarith, by linarith⟩
  obtain ⟨a, b, c, d⟩ := (altitudePath_regular (A := A) (G := G) hv hA hp
    ⟨by linarith, by linarith⟩ (ties s hs)).2 t
  rw [← hx] at a b c d
  exact ⟨a, b, c, d.imp_right fun h => ⟨half s hs h.1, _, h.2⟩⟩

end chart

/-- **The straight cover of an altitude carrier with no middle row.** The carrier carries the
apex row only, or it is a band which carries exactly the two rows at its ends. -/
theorem altitudeStraightCover_twoRows :
    ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
      ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
        ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
          (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ carried : Finset (Fin n),
            (∀ i, i ∈ carried ↔ Carries v L K (rows i).contact) →
            (∃ i ∈ carried, AltitudeRow (rows i).row) →
              (∃ a, carried = {a} ∧ (rows a).row.owner = .apex) ∨
                ∃ (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
                  AltitudeStraightData rows K carried x width endRow none := by
  intro v hv hs L hL clock n rows census proper K hK carried hcarried hex
  obtain ⟨i₀, hi₀, halt⟩ := hex
  obtain ⟨A, G₀, hA, hKG₀, -⟩ :=
    altitude_carrier hv hs hL clock (rows i₀) (proper i₀) halt hK ((hcarried i₀).mp hi₀)
  obtain ⟨G, k, hk, hfam, -, -⟩ := exists_kind G₀
  have hcs := A.scale_pos
  have hKG : K = altitudeFamily A G := by
    rw [hKG₀, altitudeFamily, altitudeFamily, hfam]
  -- the rows and their places
  have fwd (i : Fin n) (hi : i ∈ carried) :
      ∃ r, Occurs A G r ∧ OnSegment A G r (rows i).contact :=
    onSegment_of_carries A G hv hKG ((hcarried i).mp hi)
  have bwd (r : ℝ) (hr : Occurs A G r) : ∃ i ∈ carried, OnSegment A G r (rows i).contact := by
    obtain ⟨i, h1, h2⟩ := exists_row_of_occurs A G hv hL hA clock census hKG hr
    exact ⟨i, (hcarried i).mpr h2, h1⟩
  have uniq {r : ℝ} {i j : Fin n} (hi : OnSegment A G r (rows i).contact)
      (hj : OnSegment A G r (rows j).contact) : i = j := by
    refine census.injOn (mem_univ i) (mem_univ j) ?_
    exact (smul_right_injective Point hcs.ne').image_injective (hi.trans hj.symm)
  have diff {r r' : ℝ} {i j : Fin n} (hr : Occurs A G r) (hr' : Occurs A G r') (ne : r ≠ r')
      (hi : OnSegment A G r (rows i).contact) (hj : OnSegment A G r' (rows j).contact) :
      i ≠ j := by
    rintro rfl
    exact ne (end_segment_injective G hr.1 hr'.1 (hi.symm.trans hj))
  have own {r : ℝ} {i : Fin n} (hr : Occurs A G r) (hi : OnSegment A G r (rows i).contact) :=
    row_of_onSegment A G (rows i) hA hr hi
  have mem_params (r : ℝ) (hr : Occurs A G r) : r ∈ params G := hr.1.mem_params
  have cases_of (r : ℝ) (hr : Occurs A G r) :
      (r = 0 ∧ ActiveEdge A.vertices G.j.succ G.k.succ) ∨ (r = 1 ∧ sqK G = 2 * pairing G) ∨
        (r = -1 ∧ sqJ G = 2 * pairing G) := by
    rcases hr.1 with h | h | h
    exacts [Or.inl ⟨h, hr.2 h⟩, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have occ0 (h : ActiveEdge A.vertices G.j.succ G.k.succ) : Occurs A G 0 :=
    ⟨Or.inl rfl, fun _ => h⟩
  have occP (t : sqK G = 2 * pairing G) : Occurs A G 1 :=
    ⟨Or.inr (Or.inl ⟨rfl, t⟩), fun c => absurd c one_ne_zero⟩
  have occN (t : sqJ G = 2 * pairing G) : Occurs A G (-1) :=
    ⟨Or.inr (Or.inr ⟨rfl, t⟩), fun c => absurd c (by norm_num)⟩
  have jk (h : ¬ (sqK G = 2 * pairing G ∧ sqJ G = 2 * pairing G)) :
      ActiveEdge A.vertices G.j.succ G.k.succ := by
    by_contra c
    exact h (ties_of_inactive G c)
  -- the band of a parameter segment
  have hW : 0 < ‖drift G‖ := norm_pos_iff.mpr (drift_ne_zero G)
  have band (lo len : ℝ) (hlen : 0 < len) (hsub : Icc lo (lo + len) ⊆ params G)
      (hcover : ∀ p ∈ params G, p ∈ Icc lo (lo + len)) :
      ∃ (x : ℝ → Path) (width : ℝ), (∀ s, x s = altitudePath A G (lo + s * A.scale / ‖drift G‖)) ∧
        lo + width * A.scale / ‖drift G‖ = lo + len ∧
        lo + width / 2 * A.scale / ‖drift G‖ = lo + len / 2 ∧
        StraightBand v x width ∧ ContinuousOn x (Icc 0 width) ∧
        K = (⋃ s ∈ Icc 0 width, range (timeShift (x s))) ∧
        (∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width, x t ∈ range (timeShift (x s)) → s = t) ∧
        (∀ s ∈ Icc 0 width, ∀ t, x s (-t) = x s t) ∧
        (∀ s ∈ Icc 0 width, ∀ c, timeShift (x s) c = x s → ∃ k : ℤ, c = (k : ℝ) * L) := by
    set W := ‖drift G‖ with hWd
    set width := len * W / A.scale with hwidth
    have hw : 0 < width := div_pos (mul_pos hlen hW) hcs
    have hend : width * A.scale / W = len := by
      rw [hwidth]
      field_simp
    have hmap (s : ℝ) (h : s ∈ Icc 0 width) : lo + s * A.scale / W ∈ params G := by
      refine hsub ⟨?_, ?_⟩
      · have := div_nonneg (mul_nonneg h.1 hcs.le) hW.le
        linarith
      · have h1 : s * A.scale / W ≤ width * A.scale / W :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 hcs.le) hW.le
        linarith
    have hsurj (p : ℝ) (hp : p ∈ params G) :
        ∃ s ∈ Icc 0 width, lo + s * A.scale / W = p := by
      have h := hcover p hp
      refine ⟨(p - lo) * W / A.scale, ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (mul_nonneg (by linarith [h.1]) hW.le) hcs.le
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [h.2]) hW.le) hcs.le
      · field_simp
        ring
    set x : ℝ → Path := fun s => altitudePath A G (lo + s * A.scale / W) with hx
    have hper (p : ℝ) : Function.Periodic (altitudePath A G p) L := fun t => by
      rw [altitudePath_apply, altitudePath_apply, mul_add, hA, path_periodic]
    have hfamily (p : ℝ) (hp : p ∈ params G) (d : ℝ) :
        timeShift (altitudePath A G p) d ∈ K := by
      rw [hKG]
      refine ⟨-(A.scale * d), p, hp, ContinuousMap.ext fun t => ?_⟩
      rw [shiftPath_apply, scalePath_apply, timeShift_apply, altitudePath_apply, smul_smul,
        mul_inv_cancel₀ hcs.ne', one_smul, mul_add, mul_div_cancel₀ _ hcs.ne',
        neg_add_cancel_right]
    have hrays (s : ℝ) (h : s ∈ Icc 0 width) : PeriodicRay v L (x s) := by
      have h1 := hfamily _ (hmap s h) 0
      have h2 : timeShift (x s) 0 = x s := by
        ext1 t
        rw [timeShift_apply, add_zero]
      change timeShift (x s) 0 ∈ K at h1
      rw [h2, hKG] at h1
      exact altitudeFamily_subset_rays hv hA h1
    refine ⟨x, width, fun _ => rfl, by rw [hend], ?_,
      straightBand_altitude hv hw hmap, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show width / 2 * A.scale / W = width * A.scale / W / 2 by ring, hend]
    · have hc : Continuous fun s : ℝ => lo + s * A.scale / W := by fun_prop
      exact (((continuous_scalePath _).comp (continuous_path G)).comp hc).continuousOn
    · refine Subset.antisymm (fun y hy => ?_) ?_
      · rw [hKG] at hy
        obtain ⟨d, p, hp, h⟩ := hy
        obtain ⟨s, hs, hsp⟩ := hsurj p hp
        refine mem_iUnion₂.mpr ⟨s, hs, -(d / A.scale), ContinuousMap.ext fun t => ?_⟩
        have h1 := congrArg (fun z : Path => z (A.scale * t - d)) h
        simp only [shiftPath_apply, scalePath_apply, sub_add_cancel,
          mul_div_cancel_left₀ _ hcs.ne'] at h1
        rw [timeShift_apply, hx]
        dsimp only
        rw [hsp, altitudePath_apply, mul_add, mul_neg, mul_div_cancel₀ _ hcs.ne',
          ← sub_eq_add_neg, ← h1, smul_smul, inv_mul_cancel₀ hcs.ne', one_smul]
      · refine iUnion₂_subset fun s h => ?_
        rintro _ ⟨d, rfl⟩
        exact hfamily _ (hmap s h) d
    · intro s hs' t ht h
      have h1 := param_eq_of_mem_orbit (hmap s hs') (hmap t ht) h
      have h2 := add_left_cancel h1
      rw [div_left_inj' hW.ne'] at h2
      exact mul_right_cancel₀ hcs.ne' h2
    · intro s _ t
      change altitudePath A G _ (-t) = altitudePath A G _ t
      rw [altitudePath_apply, altitudePath_apply, mul_neg, path_neg]
    · intro s h c hc
      refine period_eq_int_mul hv hs hL clock.ge (hrays s h) c fun u => ?_
      exact congrArg (fun z : Path => z u) hc
  have carriesAt {r : ℝ} {i : Fin n} (hr : Occurs A G r) (hi : OnSegment A G r (rows i).contact) :=
    carries_member hv hL hA hr hi
  have list (rs : List ℝ) (only : ∀ r, Occurs A G r → r ∈ rs) (i : Fin n) (hi : i ∈ carried) :
      ∃ r ∈ rs, Occurs A G r ∧ OnSegment A G r (rows i).contact := by
    obtain ⟨r, hr, h⟩ := fwd i hi
    exact ⟨r, only r hr, hr, h⟩
  have tieK : (1 : ℝ) ∈ params G ↔ sqK G = 2 * pairing G := by
    refine ⟨fun h => ?_, fun h => (occP h).1.mem_params⟩
    rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h one_ne_zero
    · exact h
    · linarith [h.2]
  have tieJ : (-1 : ℝ) ∈ params G ↔ sqJ G = 2 * pairing G := by
    refine ⟨fun h => ?_, fun h => (occN h).1.mem_params⟩
    rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
    · norm_num at h
    · linarith [h.1]
    · exact h
  cases k with
  | signedBand =>
      -- two ties
      have hj : sqJ G = 2 * pairing G := tieJ.mp (by
        rw [hk]
        exact ⟨le_rfl, by norm_num⟩)
      have hk' : sqK G = 2 * pairing G := tieK.mp (by
        rw [hk]
        exact ⟨by norm_num, le_rfl⟩)
      right
      have hp : ∀ p, p ∈ params G ↔ p ∈ Icc (-1 : ℝ) (-1 + 2) := by
        intro p
        rw [show (-1 : ℝ) + 2 = 1 by norm_num]
        constructor
        · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
          · rw [h]
            exact ⟨by norm_num, zero_le_one⟩
          · exact ⟨by linarith [h.1], h.2⟩
          · exact ⟨h.1, by linarith [h.2]⟩
        · intro h
          rcases le_total 0 p with h1 | h1
          · exact Or.inr (Or.inl ⟨hk', h1, h.2⟩)
          · exact Or.inr (Or.inr ⟨hj, h.1, h1⟩)
      obtain ⟨x, width, hx, hend, -, hb, hc, hu, hinj, hret, hprim⟩ :=
        band (-1) 2 two_pos (fun p h => (hp p).mpr h) (fun p h => (hp p).mp h)
      have x0 : x 0 = altitudePath A G (-1) := by
        rw [hx, zero_mul, zero_div, add_zero]
      have x1 : x width = altitudePath A G 1 := by
        rw [hx, hend]
        norm_num
      obtain ⟨t, ht, htS⟩ := bwd _ (occN hj)
      obtain ⟨u, hu', huS⟩ := bwd _ (occP hk')
      have tu : t ≠ u := diff (occN hj) (occP hk') (by norm_num) htS huS
      let endRow : Bool → Fin n := fun b => if b then u else t
      have hcar (b : Bool) : Carries v L (range (timeShift (x (if b then width else 0))))
          (rows (endRow b)).contact := by
        cases b
        · change Carries v L (range (timeShift (x 0))) (rows t).contact
          rw [x0]
          exact carriesAt (occN hj) htS
        · change Carries v L (range (timeShift (x width))) (rows u).contact
          rw [x1]
          exact carriesAt (occP hk') huS
      have dir : DirectedBand (ι := Fin 1) v L width (fun _ => x) :=
        directed_of hv hL hA two_pos (fun p h => (hp p).mpr h) hb.width_pos hend hx
      have reg : ∀ s ∈ Ioo 0 width, ∀ t, _ := regular_of hv hA
        (fun p h => (hp p).mpr h) (by norm_num) (by norm_num) hend hx
        (fun _ _ _ => ⟨hj, hk'⟩) (fun s _ h => by
          have h1 : s * A.scale / ‖drift G‖ = 1 := by linarith
          have h2 : width * A.scale / ‖drift G‖ = 2 := by linarith [hend]
          rw [div_eq_iff hW.ne'] at h1 h2
          exact mul_right_cancel₀ hcs.ne' (by linear_combination h1 - h2 / 2))
      have inc (b : Bool) : ∃ (m : Point) (tA ξ₀ : ℝ),
          IncomingWindow v x width b 0 m tA ξ₀ := by
        have he : -1 + width * A.scale / ‖drift G‖ = 1 := by
          rw [hend]
          norm_num
        rw [funext hx]
        cases b
        · refine incomingWindow_tie_neg hv hj hb.width_pos.le fun s hs => ?_
          change _ = -1 + 1 * (|s - 0| * A.scale / ‖drift G‖)
          rw [sub_zero, abs_of_nonneg hs.1, one_mul]
        · refine incomingWindow_tie_pos hv hk' hb.width_pos.le fun s hs => ?_
          change _ = 1 + -1 * (|s - width| * A.scale / ‖drift G‖)
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          linear_combination he
      have tT := (own (occN hj) htS).2 (by norm_num)
      have uT := (own (occP hk') huS).2 one_ne_zero
      have act := not_active_of_two_ties (A := A) hj hk'
      have hset : carried = {t, u} ∪ (none : Option (Fin n)).toFinset := by
        ext i
        simp only [Option.toFinset_none, Finset.union_empty, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hi
          obtain ⟨r, hr, hS⟩ := fwd i hi
          rcases cases_of r hr with ⟨-, c⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact absurd c act
          · exact Or.inr (uniq hS huS)
          · exact Or.inl (uniq hS htS)
        · rintro (rfl | rfl)
          exacts [ht, hu']
      exact ⟨x, width, endRow, ⟨hb, inc, dir, reg, hc, hu, hinj, hret, hprim, hset, tu, hcar,
        Or.inr tT, uT, fun a' ha' => by simp at ha'⟩⟩
  | halfBand =>
      -- one tie
      have hk' : sqK G = 2 * pairing G := tieK.mp (by
        rw [hk]
        exact ⟨zero_le_one, le_rfl⟩)
      have hj : ¬ sqJ G = 2 * pairing G := fun h => by
        have h1 := tieJ.mpr h
        rw [hk] at h1
        exact absurd h1.1 (by norm_num)
      right
      have hp : ∀ p, p ∈ params G ↔ p ∈ Icc (0 : ℝ) (0 + 1) := by
        intro p
        rw [zero_add, hk]
        rfl
      obtain ⟨x, width, hx, hend, -, hb, hc, hu, hinj, hret, hprim⟩ :=
        band 0 1 one_pos (fun p h => (hp p).mpr h) (fun p h => (hp p).mp h)
      have x0 : x 0 = altitudePath A G 0 := by
        rw [hx, zero_mul, zero_div, add_zero]
      have x1 : x width = altitudePath A G 1 := by
        rw [hx, hend, zero_add]
      have act := jk (fun h => hj h.2)
      obtain ⟨a, ha, haS⟩ := bwd _ (occ0 act)
      obtain ⟨u, hu', huS⟩ := bwd _ (occP hk')
      have au : a ≠ u := diff (occ0 act) (occP hk') zero_ne_one haS huS
      let endRow : Bool → Fin n := fun b => if b then u else a
      have hcar (b : Bool) : Carries v L (range (timeShift (x (if b then width else 0))))
          (rows (endRow b)).contact := by
        cases b
        · change Carries v L (range (timeShift (x 0))) (rows a).contact
          rw [x0]
          exact carriesAt (occ0 act) haS
        · change Carries v L (range (timeShift (x width))) (rows u).contact
          rw [x1]
          exact carriesAt (occP hk') huS
      have dir : DirectedBand (ι := Fin 1) v L width (fun _ => x) :=
        directed_of hv hL hA one_pos (fun p h => (hp p).mpr h) hb.width_pos hend hx
      have reg : ∀ s ∈ Ioo 0 width, ∀ t, _ := regular_of hv hA
        (fun p h => (hp p).mpr h) (by norm_num) (by norm_num) hend hx
        (fun s hs h => absurd h (by
          rw [zero_add]
          exact (div_pos (mul_pos hs.1 hcs) hW).ne'))
        (fun s hs h => absurd h (by
          rw [zero_add]
          exact (div_pos (mul_pos hs.1 hcs) hW).ne'))
      have inc (b : Bool) : ∃ (m : Point) (tA ξ₀ : ℝ),
          IncomingWindow v x width b 0 m tA ξ₀ := by
        have he : 0 + width * A.scale / ‖drift G‖ = 1 := by rw [hend, zero_add]
        rw [funext hx]
        cases b
        · refine incomingWindow_apex hv hb.width_pos.le fun s hs => ?_
          change _ = 0 + 1 * (|s - 0| * A.scale / ‖drift G‖)
          rw [sub_zero, abs_of_nonneg hs.1, one_mul]
        · refine incomingWindow_tie_pos hv hk' hb.width_pos.le fun s hs => ?_
          change _ = 1 + -1 * (|s - width| * A.scale / ‖drift G‖)
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          linear_combination he
      have aO := (own (occ0 act) haS).1 rfl
      have uT := (own (occP hk') huS).2 one_ne_zero
      have hset : carried = {a, u} ∪ (none : Option (Fin n)).toFinset := by
        ext i
        simp only [Option.toFinset_none, Finset.union_empty, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hi
          obtain ⟨r, hr, hS⟩ := fwd i hi
          rcases cases_of r hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, c⟩
          · exact Or.inl (uniq hS haS)
          · exact Or.inr (uniq hS huS)
          · exact absurd c hj
        · rintro (rfl | rfl)
          exacts [ha, hu']
      exact ⟨x, width, endRow, ⟨hb, inc, dir, reg, hc, hu, hinj, hret, hprim, hset, au, hcar,
        Or.inl ⟨aO, rfl⟩, uT, fun a' ha' => by simp at ha'⟩⟩
  | isolated =>
      -- no tie: a single orbit
      left
      have hk' : ¬ sqK G = 2 * pairing G := fun h => by
        have h1 := tieK.mpr h
        rw [hk] at h1
        exact absurd h1.2 (by norm_num)
      have hj : ¬ sqJ G = 2 * pairing G := fun h => by
        have h1 := tieJ.mpr h
        rw [hk] at h1
        exact absurd h1.1 (by norm_num)
      have act := jk (fun h => hj h.2)
      obtain ⟨a, ha, haS⟩ := bwd _ (occ0 act)
      refine ⟨a, ?_, (own (occ0 act) haS).1 rfl⟩
      ext i
      rw [Finset.mem_singleton]
      refine ⟨fun hi => ?_, fun h => h ▸ ha⟩
      obtain ⟨r, hr, hS⟩ := fwd i hi
      rcases cases_of r hr with ⟨rfl, -⟩ | ⟨-, c⟩ | ⟨-, c⟩
      · exact uniq hS haS
      · exact absurd c hk'
      · exact absurd c hj

end HearingTetrahedra.Wave.OrbitCover
