import HearingTetrahedra.Wave.OrbitCover.AltitudeCensusRows
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustCarrier

/-!
# The census of rows on the altitude carrier

The carrier of an altitude row carries, of a complete first-active census: the apex row alone
without a width tie; the apex row and one perpendicular row with one tie; the apex row and two
perpendicular rows with two ties; the two perpendicular rows alone when the edge of the two
planar faces is not active. No planar row lies on it.
-/

noncomputable section

open Set Matrix WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open ProductEndpoint
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse
open HearingTetrahedra.AreaNormals (Vec len opening)
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

/-- A perpendicular row of unit resultant with a frozen pole. -/
def TiedPerpendicular (r : Row) : Prop :=
  (r.owner = .tieI ∨ r.owner = .tieK) ∧ r.key.Q = 1 ∧ r.fixed.isPole

/-- Two faces are the two given faces. -/
def SamePair (a b p q : Face) : Prop := a = p ∧ b = q ∨ a = q ∧ b = p

private theorem activeEdge_symm {w : Face → Point} {a b : Face} (h : ActiveEdge w a b) :
    ActiveEdge w b a :=
  ⟨h.1.symm, fun e => h.2 (by rwa [dihedral_comm w a b])⟩

private theorem samePair_of {a b p q : Face} (ab : a ≠ b) (ha : a = p ∨ a = q)
    (hb : b = p ∨ b = q) : SamePair a b p q := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) ab
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) ab

/-- The least perimeter is a lower bound for every feasible triangle. -/
theorem le_perimeter_of_clock {v : Face → Point} {L : ℝ}
    (clock : firstActive v = (L : WithTop ℝ)) {u : Triple} (hu : FeasibleTriangle v u) :
    L ≤ trianglePerimeter u := by
  have hne : {t : Triple | FeasibleTriangle v t}.Nonempty := ⟨u, hu⟩
  rw [firstActive, if_pos hne, WithTop.coe_eq_coe] at clock
  rw [← clock]
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨t, -, rfl⟩
  unfold trianglePerimeter
  positivity

namespace ProductChart

variable {w : Face → Point} (G : ProductGeometry w)

/-- A point of a segment member lies at a time of the unit interval. -/
theorem mem_segment_end {r : ℝ} (hr : IsEnd G r) {z : Point}
    (hz : z ∈ segment ℝ (path G r 0) (path G r 1)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, path G r τ = z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hτ : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  refine ⟨b, hτ, ?_⟩
  rw [affine_end G hr hτ, show 1 - b = a by linarith]

/-- The faces of an active corner on an end member, and the time of the corner. -/
theorem end_faces {r : ℝ} (hr : IsEnd G r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {a b : Face}
    (active : ActiveEdge w a b) (ha : bary w a (path G r τ) = 0)
    (hb : bary w b (path G r τ) = 0) :
    (r = 0 ∧ τ = 1 ∧ SamePair a b G.j.succ G.k.succ) ∨
      (r = 1 ∧ τ = 0 ∧ SamePair a b 0 G.k.succ) ∨
        (r = -1 ∧ τ = 0 ∧ SamePair a b 0 G.j.succ) := by
  have corner := two_faces G hr.mem_params hτ active.1 ha hb
  obtain ⟨z0, zi, zj, zk⟩ := zeros G hr.mem_params hτ
  have at_time (m : Face) (hm : bary w m (path G r τ) = 0) :
      (m = 0 ∧ τ = 0) ∨ (m = G.i.succ ∧ τ = 1) ∨ (m = G.j.succ ∧ τ = 1 + min r 0) ∨
        (m = G.k.succ ∧ τ = 1 - max r 0) := by
    rcases face_cases G m with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, z0.mp hm⟩
    · exact Or.inr (Or.inl ⟨rfl, zi.mp hm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, zj.mp hm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, zk.mp hm⟩))
  have noJ := not_active_axial G G.orthogonal_j
  have noK := not_active_axial G G.orthogonal_k
  have axial (m : Face) (no : ¬ ActiveEdge w G.i.succ m)
      (p : SamePair a b G.i.succ m) : False := by
    rcases p with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · exact no (ea ▸ eb ▸ active)
    · exact no (ea ▸ eb ▸ activeEdge_symm active)
  rcases hr with h | ⟨h, -⟩ | ⟨h, -⟩
  · -- the altitude
    have t1 : τ = 1 := by
      rcases corner with c | ⟨-, c | c⟩
      · exact c
      · rw [h] at c
        exact absurd c zero_ne_one
      · rw [h] at c
        norm_num at c
    have only (m : Face) (hm : bary w m (path G r τ) = 0) :
        m = G.i.succ ∨ m = G.j.succ ∨ m = G.k.succ := by
      rcases at_time m hm with ⟨-, t⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd (t1.symm.trans t) one_ne_zero
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e)]
    refine Or.inl ⟨h, t1, ?_⟩
    rcases only a ha with ea | ea
    · rcases only b hb with eb | eb | eb
      · exact absurd (ea.trans eb.symm) active.1
      · exact (axial _ noJ (Or.inl ⟨ea, eb⟩)).elim
      · exact (axial _ noK (Or.inl ⟨ea, eb⟩)).elim
    · rcases only b hb with eb | eb
      · rcases ea with ea | ea
        · exact (axial _ noJ (Or.inr ⟨ea, eb⟩)).elim
        · exact (axial _ noK (Or.inr ⟨ea, eb⟩)).elim
      · exact samePair_of active.1 ea eb
  · rcases corner with t1 | ⟨t0, -⟩
    · have only (m : Face) (hm : bary w m (path G r τ) = 0) :
          m = G.i.succ ∨ m = G.j.succ := by
        rcases at_time m hm with ⟨-, t⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, t⟩
        · exact absurd (t1.symm.trans t) one_ne_zero
        · exact Or.inl e
        · exact Or.inr e
        · rw [h, max_eq_left zero_le_one] at t
          linarith
      exact (axial _ noJ (samePair_of active.1 (only a ha) (only b hb))).elim
    · have only (m : Face) (hm : bary w m (path G r τ) = 0) : m = 0 ∨ m = G.k.succ := by
        rcases at_time m hm with ⟨e, -⟩ | ⟨-, t⟩ | ⟨-, t⟩ | ⟨e, -⟩
        · exact Or.inl e
        · exact absurd (t.symm.trans t0) one_ne_zero
        · rw [h, min_eq_right zero_le_one] at t
          linarith
        · exact Or.inr e
      exact Or.inr (Or.inl ⟨h, t0, samePair_of active.1 (only a ha) (only b hb)⟩)
  · rcases corner with t1 | ⟨t0, -⟩
    · have only (m : Face) (hm : bary w m (path G r τ) = 0) :
          m = G.i.succ ∨ m = G.k.succ := by
        rcases at_time m hm with ⟨-, t⟩ | ⟨e, -⟩ | ⟨-, t⟩ | ⟨e, -⟩
        · exact absurd (t1.symm.trans t) one_ne_zero
        · exact Or.inl e
        · rw [h, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0)] at t
          linarith
        · exact Or.inr e
      exact (axial _ noK (samePair_of active.1 (only a ha) (only b hb))).elim
    · have only (m : Face) (hm : bary w m (path G r τ) = 0) : m = 0 ∨ m = G.j.succ := by
        rcases at_time m hm with ⟨e, -⟩ | ⟨-, t⟩ | ⟨e, -⟩ | ⟨-, t⟩
        · exact Or.inl e
        · exact absurd (t.symm.trans t0) one_ne_zero
        · exact Or.inr e
        · rw [h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at t
          linarith
      exact Or.inr (Or.inr ⟨h, t0, samePair_of active.1 (only a ha) (only b hb)⟩)

/-- Every face meets an end member at one of its two ends. -/
theorem end_cover {r : ℝ} (hr : IsEnd G r) (m : Face) :
    bary w m (path G r 0) = 0 ∨ bary w m (path G r 1) = 0 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := zeros G hr.mem_params z
  have h1 := zeros G hr.mem_params o
  have val : (min r 0 = 0 ∨ min r 0 = -1) ∧ (max r 0 = 0 ∨ max r 0 = 1) := by
    rcases hr with h | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  rcases face_cases G m with rfl | rfl | rfl | rfl
  · exact Or.inl (h0.1.mpr rfl)
  · exact Or.inr (h1.2.1.mpr rfl)
  · rcases val.1 with e | e
    · exact Or.inr (h1.2.2.1.mpr (by rw [e, add_zero]))
    · exact Or.inl (h0.2.2.1.mpr (by rw [e]; ring))
  · rcases val.2 with e | e
    · exact Or.inr (h1.2.2.2.mpr (by rw [e, sub_zero]))
    · exact Or.inl (h0.2.2.2.mpr (by rw [e, sub_self]))

/-- The segments of different end members are different. -/
theorem end_segment_injective {r s : ℝ} (hr : IsEnd G r) (hs : IsEnd G s)
    (h : segment ℝ (path G r 0) (path G r 1) = segment ℝ (path G s 0) (path G s 1)) :
    r = s := by
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- no point of the other segment lies on both faces
  have apart (p q : ℝ) (hp : IsEnd G p) (hq : IsEnd G q) (m n : Face)
      (e : segment ℝ (path G p 0) (path G p 1) = segment ℝ (path G q 0) (path G q 1))
      (tm tn : ℝ) (ne : tm ≠ tn)
      (hm : ∀ τ ∈ Icc (0 : ℝ) 1, bary w m (path G q τ) = 0 → τ = tm)
      (hn : ∀ τ ∈ Icc (0 : ℝ) 1, bary w n (path G q τ) = 0 → τ = tn)
      (am : bary w m (path G p 1) = 0) (an : bary w n (path G p 1) = 0) : False := by
    obtain ⟨τ, hτ, eτ⟩ := mem_segment_end G hq (e ▸ right_mem_segment ℝ _ _)
    exact ne ((hm τ hτ (eτ ▸ am)).symm.trans (hn τ hτ (eτ ▸ an)))
  have P (t : sqK G = 2 * pairing G) : IsEnd G 1 := Or.inr (Or.inl ⟨rfl, t⟩)
  have N (t : sqJ G = 2 * pairing G) : IsEnd G (-1) := Or.inr (Or.inr ⟨rfl, t⟩)
  have A : IsEnd G 0 := Or.inl rfl
  have zj (p : ℝ) (hp : IsEnd G p) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
      (c : bary w G.j.succ (path G p τ) = 0) : τ = 1 + min p 0 :=
    (zeros G hp.mem_params hτ).2.2.1.mp c
  have zk (p : ℝ) (hp : IsEnd G p) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
      (c : bary w G.k.succ (path G p τ) = 0) : τ = 1 - max p 0 :=
    (zeros G hp.mem_params hτ).2.2.2.mp c
  have zi (p : ℝ) (hp : IsEnd G p) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
      (c : bary w G.i.succ (path G p τ) = 0) : τ = 1 :=
    (zeros G hp.mem_params hτ).2.1.mp c
  have aj : bary w G.j.succ (path G 0 1) = 0 :=
    (zeros G A.mem_params o).2.2.1.mpr (by rw [min_self, add_zero])
  have ak : bary w G.k.succ (path G 0 1) = 0 :=
    (zeros G A.mem_params o).2.2.2.mpr (by rw [max_self, sub_zero])
  have n1 : (-1 : ℝ) ≤ 0 := by norm_num
  have c01 (t : sqK G = 2 * pairing G)
      (e : segment ℝ (path G 0 0) (path G 0 1) = segment ℝ (path G 1 0) (path G 1 1)) : False :=
    apart 0 1 A (P t) _ _ e 1 0 one_ne_zero
      (fun τ hτ c => by rw [zj 1 (P t) τ hτ c, min_eq_right zero_le_one, add_zero])
      (fun τ hτ c => by rw [zk 1 (P t) τ hτ c, max_eq_left zero_le_one, sub_self]) aj ak
  have c0n (t : sqJ G = 2 * pairing G)
      (e : segment ℝ (path G 0 0) (path G 0 1) = segment ℝ (path G (-1) 0) (path G (-1) 1)) :
      False :=
    apart 0 (-1) A (N t) _ _ e 0 1 zero_ne_one
      (fun τ hτ c => by rw [zj (-1) (N t) τ hτ c, min_eq_left n1]; ring)
      (fun τ hτ c => by rw [zk (-1) (N t) τ hτ c, max_eq_right n1, sub_zero]) aj ak
  have c1n (t : sqK G = 2 * pairing G) (t' : sqJ G = 2 * pairing G)
      (e : segment ℝ (path G 1 0) (path G 1 1) = segment ℝ (path G (-1) 0) (path G (-1) 1)) :
      False :=
    apart 1 (-1) (P t) (N t') G.i.succ G.j.succ e 1 0 one_ne_zero
      (fun τ hτ c => zi (-1) (N t') τ hτ c)
      (fun τ hτ c => by rw [zj (-1) (N t') τ hτ c, min_eq_left n1]; ring)
      ((zeros G (P t).mem_params o).2.1.mpr rfl)
      ((zeros G (P t).mem_params o).2.2.1.mpr (by rw [min_eq_right zero_le_one, add_zero]))
  rcases hr with rfl | ⟨rfl, tr⟩ | ⟨rfl, tr⟩ <;> rcases hs with rfl | ⟨rfl, ts⟩ | ⟨rfl, ts⟩
  · rfl
  · exact (c01 ts h).elim
  · exact (c0n ts h).elim
  · exact (c01 tr h.symm).elim
  · rfl
  · exact (c1n tr ts h).elim
  · exact (c0n tr h.symm).elim
  · exact (c1n ts tr h.symm).elim
  · rfl

end ProductChart

open ProductChart

variable {v : Face → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
/-- The contact set of a row, read in the chart, is the segment of a member. -/
def OnSegment (A : MinimumAltitudeChart v) (G : ProductGeometry A.vertices) (r : ℝ)
    (S : Set Point) : Prop :=
  (fun x => A.scale • x) '' S = segment ℝ (path G r 0) (path G r 1)

/-- The members which carry rows: an end member whose corner edge is active. -/
def Occurs (A : MinimumAltitudeChart v) (G : ProductGeometry A.vertices) (r : ℝ) : Prop :=
  IsEnd G r ∧ (r = 0 → ActiveEdge A.vertices G.j.succ G.k.succ)

section Chart

variable (A : MinimumAltitudeChart v)

private theorem chart_dihedral (hv : AffineIndependent ℝ v) (a b : Face) :
    dihedral A.vertices a b = dihedral v (A.perm a) (A.perm b) := by
  change dihedral ((A.scale • v) ∘ A.perm) a b = _
  rw [dihedral_permute _ (affineIndependent_smul v hv A.scale_pos),
    dihedral_smul v hv A.scale_pos]

private theorem chart_active (hv : AffineIndependent ℝ v) (a b : Face) :
    ActiveEdge A.vertices a b ↔ ActiveEdge v (A.perm a) (A.perm b) := by
  simp only [ActiveEdge, chart_dihedral A hv, ne_eq, A.perm.injective.eq_iff]

private theorem image_contact (c : ℝ) (q : Triple) :
    (fun x : Point => c • x) '' contactSet q = convexHull ℝ {c • q.1, c • q.2.1, c • q.2.2} := by
  have h := (LinearMap.lsmul ℝ Point c).image_convexHull {q.1, q.2.1, q.2.2}
  simp only [image_insert_eq, image_singleton, LinearMap.lsmul_apply] at h
  exact h

variable (G : ProductGeometry A.vertices)

/-- A row carried by the family of the chart has the contact set of a member. -/
theorem onSegment_of_carries (hv : AffineIndependent ℝ v) {K : Set Path}
    (hKG : K = altitudeFamily A G) {S : Set Point} (hc : Carries v L K S) :
    ∃ r, Occurs A G r ∧ OnSegment A G r S := by
  obtain ⟨q, hq, hf, -, y, hy, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hc
  rw [hKG] at hy
  obtain ⟨d, r, hr, h⟩ := hy
  have hcs := A.scale_pos
  have vis (t : ℝ) : ∃ u, path G r u = A.scale • y t := by
    refine ⟨A.scale * t - d, ?_⟩
    rw [← h, shiftPath_apply, scalePath_apply, sub_add_cancel, mul_div_cancel_left₀ _ hcs.ne']
  obtain ⟨-, -, -, ⟨a, b, hab, ha, hb⟩, cover⟩ := hf
  have val (m : Face) (x : Point) : bary A.vertices m (A.scale • x) = bary v (A.perm m) x :=
    chart_bary A hv m x
  have act : ActiveEdge A.vertices (A.perm.symm a) (A.perm.symm b) := by
    rwa [chart_active A hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have ha' : bary A.vertices (A.perm.symm a) (A.scale • q.1) = 0 := by
    rw [val, Equiv.apply_symm_apply]
    exact mem_faces.mp ha
  have hb' : bary A.vertices (A.perm.symm b) (A.scale • q.1) = 0 := by
    rw [val, Equiv.apply_symm_apply]
    exact mem_faces.mp hb
  have cov (m : Face) : bary A.vertices m (A.scale • q.1) = 0 ∨
      bary A.vertices m (A.scale • q.2.1) = 0 ∨ bary A.vertices m (A.scale • q.2.2) = 0 := by
    simp only [val]
    simpa only [mem_faces] using cover (A.perm m)
  have h1 : ∃ u, path G r u = A.scale • q.1 := e₀ ▸ vis t₀
  have h2 : ∃ u, path G r u = A.scale • q.2.1 := e₁ ▸ vis t₁
  have h3 : ∃ u, path G r u = A.scale • q.2.2 := e₂ ▸ vis t₂
  obtain ⟨ends, hull⟩ := classify G hr h1 h2 h3 act ha' hb' cov
  refine ⟨r, ⟨ends, fun r0 => ?_⟩, ?_⟩
  · obtain ⟨u, eu⟩ := h1
    have fu : path G r (foldTime u) = A.scale • q.1 := (path_fold G r u).symm.trans eu
    rcases end_faces G ends (foldTime_mem u) act (fu ▸ ha') (fu ▸ hb') with
      ⟨-, -, p⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · rcases p with ⟨ea, eb⟩ | ⟨ea, eb⟩
      · exact ea ▸ eb ▸ act
      · exact ea ▸ eb ▸ activeEdge_symm act
    · exact absurd (r0.symm.trans c) zero_ne_one
    · rw [r0] at c
      norm_num at c
  · rw [OnSegment, ← hq, image_contact]
    exact hull

/-- Every occurring member is the contact set of a census row, and the carrier traces it. -/
theorem exists_row_of_occurs (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    (clock : firstActive v = (L : WithTop ℝ)) {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}
    (census : CompleteFirstActiveCensus v hv L hL rows) {K : Set Path}
    (hKG : K = altitudeFamily A G) {r : ℝ} (hr : Occurs A G r) :
    ∃ i, OnSegment A G r (rows i).contact ∧ Carries v L K (rows i).contact := by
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
  have feas : FeasibleTriangle v q := by
    refine ⟨ins τ, ins (1 - τ), ins (1 - τ),
      ⟨A.perm a, A.perm b, (chart_active A hv a b).mp act, face a X ha, face b X hb⟩, fun m => ?_⟩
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
  have minim : MinimizingContactSet v L (contactSet q) :=
    ⟨q, rfl, feas, per, fun u hu => per ▸ le_perimeter_of_clock clock hu⟩
  obtain ⟨i, -, hi⟩ := census.surjOn minim
  change (rows i).contact = contactSet q at hi
  have seg : convexHull ℝ {X, Y, Y} = segment ℝ (path G r 0) (path G r 1) := by
    rw [pair_eq_singleton, convexHull_pair]
    rcases hτ with h | h <;> rw [hX, hY, h]
    · rw [sub_zero]
    · rw [sub_self, segment_symm]
  refine ⟨i, ?_, ?_⟩
  · rw [OnSegment, hi, image_contact, hq]
    dsimp only
    rw [back, back]
    exact seg
  · have time (u : ℝ) : altitudePath A G r (u / A.scale) = A.scale⁻¹ • path G r u := by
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
    refine ⟨q, hi.symm, feas, per, altitudePath A G r, ?_, τ / A.scale, (τ + 1) / A.scale,
      (τ + 1) / A.scale, le1, le_rfl, le2, time τ, ?_, ?_⟩
    · rw [hKG]
      refine ⟨0, r, ends.mem_params, ContinuousMap.ext fun t => ?_⟩
      rw [shiftPath_apply, scalePath_apply, add_zero, time, back]
    · rw [time, far]
    · rw [time, far]

/-- The row of a member: the apex row on the altitude, a tied perpendicular row on a tie. -/
theorem row_of_onSegment (P : PhysicalRow v hv L hL) (hA : A.scale * L = 2) {r : ℝ}
    (hr : Occurs A G r) (hS : OnSegment A G r P.contact) :
    (r = 0 → P.row.owner = .apex) ∧ (r ≠ 0 → TiedPerpendicular P.row) := by
  have hcs := A.scale_pos
  have ends := hr.1
  have half : L / 2 = A.scale⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul_div_assoc, hA, div_self two_ne_zero]
  have grad_v (m : Face) : grad v (A.perm m) = A.scale • grad A.vertices m := by
    rw [chart_grad A hv, smul_smul, mul_inv_cancel₀ hcs.ne', one_smul]
  set a := A.perm.symm (P.ρ 0) with haa
  set b := A.perm.symm (P.ρ 1) with hbb
  have pa : A.perm a = P.ρ 0 := A.perm.apply_symm_apply _
  have pb : A.perm b = P.ρ 1 := A.perm.apply_symm_apply _
  have act : ActiveEdge A.vertices a b := by
    rw [chart_active A hv, pa, pb]
    exact row_activeEdge P
  have marked : A.scale • P.cycle.1 ∈ segment ℝ (path G r 0) (path G r 1) := by
    rw [← hS]
    exact ⟨P.cycle.1, subset_convexHull ℝ _ (Or.inl rfl), rfl⟩
  obtain ⟨τ, hτ, eτ⟩ := mem_segment_end G ends marked
  have m0 : bary A.vertices a (path G r τ) = 0 := by
    rw [eτ, chart_bary A hv, pa]
    exact (row_marked P).1
  have m1 : bary A.vertices b (path G r τ) = 0 := by
    rw [eτ, chart_bary A hv, pb]
    exact (row_marked P).2
  have hQ : P.row.key.Q = ‖grad A.vertices a + grad A.vertices b‖ := by
    rw [← row_resultant P, half, ← pa, ← pb, grad_v, grad_v, ← smul_add, norm_smul,
      Real.norm_of_nonneg hcs.le, ← mul_assoc, inv_mul_cancel₀ hcs.ne', one_mul]
  have hfro : Real.sin (areaFrozenAngle v L hL P.ρ P.row.key) *
      (P.row.key.Q * ‖grad A.vertices a‖) =
        ⟪grad A.vertices a, grad A.vertices a + grad A.vertices b⟫ := by
    have h := row_frozen P
    rw [half, ← pa, ← pb, grad_v, grad_v, ← smul_add, norm_smul, Real.norm_of_nonneg hcs.le,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc A.scale⁻¹,
      inv_mul_cancel₀ hcs.ne', one_mul] at h
    exact mul_left_cancel₀ hcs.ne' (by linear_combination h)
  have F := coneForm G
  have X := F.X_pos
  have gx := F.guard_x
  have gy := F.guard_y
  have shape := P.row.shape
  refine ⟨fun r0 => ?_, fun r0 => ?_⟩
  · rcases end_faces G ends hτ act m0 m1 with ⟨-, t1, pair⟩ | ⟨c, -⟩ | ⟨c, -⟩
    swap
    · exact absurd (r0.symm.trans c) zero_ne_one
    swap
    · rw [r0] at c
      norm_num at c
    have sum : ‖grad A.vertices a + grad A.vertices b‖ ^ 2 = 1 - G.scale ^ 2 := by
      have h : ‖altitudeNormals A.vertices G.j + altitudeNormals A.vertices G.k‖ ^ 2 =
          1 - G.scale ^ 2 := by
        rw [norm_add_sq_real]
        have u := F.unit
        have e : ⟪altitudeNormals A.vertices G.j, altitudeNormals A.vertices G.k⟫ =
            -pairing G := by
          rw [pairing, neg_neg]
        have ej : sqJ G = ‖altitudeNormals A.vertices G.j‖ ^ 2 := rfl
        have ek : sqK G = ‖altitudeNormals A.vertices G.k‖ ^ 2 := rfl
        rw [e, ← ej, ← ek]
        linarith
      rcases pair with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb]
      · exact h
      · rw [add_comm]
        exact h
    have lt : P.row.key.Q < 1 := by
      have h := pow_pos G.scale_pos 2
      have q0 := P.row.key.Qpos
      rw [← hQ] at sum
      nlinarith
    have nofeet : ¬ Nonempty (OpenOppositeFeet (periodVertices v L hL) P.ρ) := by
      rintro ⟨f⟩
      have s := f.s_mem
      rw [feet_parameter P f] at s
      have zi : bary v (A.perm G.i.succ) P.cycle.1 = 0 := by
        rw [← chart_bary A hv, ← eτ]
        exact (zeros G ends.mem_params hτ).2.1.mpr t1
      have ne (m : Face) (h : G.i.succ ≠ m) : P.ρ.symm (A.perm G.i.succ) ≠ P.ρ.symm (A.perm m) :=
        fun e => h (A.perm.injective (P.ρ.symm.injective e))
      have nj : G.i.succ ≠ G.j.succ := (Fin.succ_injective _).ne G.hij
      have nk : G.i.succ ≠ G.k.succ := (Fin.succ_injective _).ne G.hik
      have not01 : P.ρ.symm (A.perm G.i.succ) ≠ 0 ∧ P.ρ.symm (A.perm G.i.succ) ≠ 1 := by
        have h1 := ne _ nj
        have h2 := ne _ nk
        rcases pair with ⟨ea, eb⟩ | ⟨ea, eb⟩
        · rw [← ea, pa, Equiv.symm_apply_apply] at h1
          rw [← eb, pb, Equiv.symm_apply_apply] at h2
          exact ⟨h1, h2⟩
        · rw [← eb, pb, Equiv.symm_apply_apply] at h1
          rw [← ea, pa, Equiv.symm_apply_apply] at h2
          exact ⟨h2, h1⟩
      have e : P.cycle.1 = (1 - P.s) • v (P.ρ 2) + P.s • v (P.ρ 3) := by
        rw [P.cycle_contact, mirrorFoot]
        module
      rw [← P.ρ.apply_symm_apply (A.perm G.i.succ), e,
        bary_combination _ _ _ (sub_add_cancel 1 P.s), FourFacePaths.bary_vertex v hv,
        FourFacePaths.bary_vertex v hv] at zi
      generalize P.ρ.symm (A.perm G.i.succ) = m at zi not01
      have m23 : m = 2 ∨ m = 3 := by
        revert not01
        fin_cases m <;> decide
      rcases m23 with rfl | rfl
      · rw [if_pos rfl, if_neg (P.ρ.injective.ne (by decide : (2 : Fin 4) ≠ 3))] at zi
        linarith [s.2]
      · rw [if_neg (P.ρ.injective.ne (by decide : (3 : Fin 4) ≠ 2)), if_pos rfl] at zi
        linarith [s.1]
    have nz : ¬ P.row.fixed.isZeroAngle := by
      intro hz
      have angle : areaFrozenAngle v L hL P.ρ P.row.key = 0 := by
        rw [P.frozen_computed, areaFrozen, frozenOfAngle] at hz
        split_ifs at hz
        exacts [hz.elim, hz]
      rw [angle, Real.sin_zero, zero_mul, inner_add_right, real_inner_self_eq_norm_sq] at hfro
      have e : ⟪altitudeNormals A.vertices G.j, altitudeNormals A.vertices G.k⟫ =
          -pairing G := by
        rw [pairing, neg_neg]
      rcases pair with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb] at hfro
      · change 0 = sqJ G + ⟪altitudeNormals A.vertices G.j, altitudeNormals A.vertices G.k⟫
          at hfro
        rw [e] at hfro
        linarith
      · change 0 = sqK G + ⟪altitudeNormals A.vertices G.k, altitudeNormals A.vertices G.j⟫
          at hfro
        rw [real_inner_comm, e] at hfro
        linarith
    cases ho : P.row.owner <;> simp only [ho] at shape
    case c3 =>
      exact (nofeet ⟨P.feet.openFeet (by rw [ho]; trivial)⟩).elim
    case ordinaryPlanar => exact absurd shape.2.2 nz
    case capPlanar => exact absurd shape.2.2 nz
    case ordinaryHA => exact absurd shape.1 lt.ne
    case apex => rfl
    case tieI => exact absurd shape.1 lt.ne
    case tieK => exact absurd shape.1 lt.ne
  · -- a tied perpendicular: the faces are the base and a tied planar face
    have tied (H : ProductGeometry A.vertices) (t : sqK H = 2 * pairing H)
        (pair : SamePair a b 0 H.k.succ) : P.row.key.Q = 1 ∧ P.row.fixed.isPole := by
      obtain ⟨h2, pos, lt, unit, inner⟩ := norm_side H t
      have Q1 : P.row.key.Q = 1 := by
        have h : ‖grad A.vertices 0 + grad A.vertices H.k.succ‖ = 1 := by
          have e : grad A.vertices 0 + grad A.vertices H.k.succ =
              -(altitudeBaseNormal A.vertices - altitudeNormals A.vertices H.k) := by
            rw [altitudeBaseNormal, altitudeNormals]
            abel
          rw [e, norm_neg, norm_second t]
        rw [hQ]
        rcases pair with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb]
        · exact h
        · rw [add_comm]
          exact h
      have order : a = H.k.succ ∧ b = 0 := by
        rcases pair with ⟨ea, eb⟩ | h
        swap
        · exact h
        have s := row_sorted P
        rw [← pa, ← pb, grad_v, grad_v, norm_smul, norm_smul, Real.norm_of_nonneg hcs.le] at s
        have s' := le_of_mul_le_mul_left s hcs
        rw [ea, eb, unit] at s'
        exact absurd lt (not_lt.mpr s')
      obtain ⟨ea, eb⟩ := order
      set β := P.row.key.angle with hβ
      set φ := areaFrozenAngle v L hL P.ρ P.row.key with hφ
      have cosβ : Real.cos β = ‖grad A.vertices H.k.succ‖ / 2 := by
        have e : β = dihedral A.vertices H.k.succ 0 := by
          rw [hβ, row_key_angle_eq_dihedral P, ← pa, ← pb, ea, eb, chart_dihedral A hv]
        rw [e, cos_dihedral_grad H.independent, inner, unit, neg_neg, mul_one,
          div_eq_div_iff pos.ne' two_ne_zero]
        linear_combination -h2
      have sinφ : Real.sin φ = Real.cos β := by
        rw [cosβ]
        rw [ea, eb, Q1, one_mul, inner_add_right, real_inner_self_eq_norm_sq, inner] at hfro
        rw [eq_div_iff two_ne_zero]
        refine mul_right_cancel₀ pos.ne' ?_
        linear_combination 2 * hfro + h2
      have chart := abs_lt.mp P.frozen_chart
      rw [← hφ] at chart
      have β0 : 0 < β := P.row.key.anglePos
      have β2 : β < Real.pi / 2 := by
        by_contra! c
        have h := Real.cos_nonpos_of_pi_div_two_le_of_le c
          (by rw [hβ, row_key_angle_eq_dihedral P]
              linarith [(dihedral_mem_Ioo v hv _ _ (P.ρ.injective.ne
                (by decide : (0 : Fin 4) ≠ 1))).2, Real.pi_pos])
        rw [cosβ] at h
        linarith
      have angle : φ = Real.pi / 2 - β := by
        refine Real.injOn_sin ⟨chart.1.le, chart.2.le⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ ?_
        rw [sinφ, Real.sin_pi_div_two_sub]
      have den : P.row.key.den (Real.tan φ) = 0 := by
        rw [Key.den, Real.arctan_tan chart.1 chart.2, Key.nu, ← hβ, angle, sub_eq_zero,
          ← Real.cos_sub_two_pi (Real.pi * (Real.pi / β))]
        congr 1
        field_simp
      refine ⟨Q1, ?_⟩
      rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_pos den]
      trivial
    have both : P.row.key.Q = 1 ∧ P.row.fixed.isPole := by
      rcases end_faces G ends hτ act m0 m1 with ⟨c, -⟩ | ⟨c, -, pair⟩ | ⟨c, -, pair⟩
      · exact absurd c r0
      · rcases ends with h | ⟨-, t⟩ | ⟨h, -⟩
        · exact absurd h r0
        · exact tied G t pair
        · rw [c] at h
          norm_num at h
      · rcases ends with h | ⟨h, -⟩ | ⟨-, t⟩
        · exact absurd h r0
        · rw [c] at h
          norm_num at h
        · exact tied G.swapPlanar (by rwa [pairing_swap]) pair
    obtain ⟨Q1, pole⟩ := both
    refine ⟨?_, Q1, pole⟩
    cases ho : P.row.owner <;> simp only [ho] at shape
    case c3 => exact absurd Q1 shape.ne
    case ordinaryPlanar => exact absurd Q1 shape.1.ne
    case capPlanar => exact absurd Q1 shape.1.ne
    case apex => exact absurd Q1 shape.1.ne
    case ordinaryHA =>
      have reg := shape.2.2.2
      cases hf : P.row.fixed <;> rw [hf] at reg pole
      · exact pole.elim
      · exact reg.elim
    case tieI => exact Or.inl rfl
    case tieK => exact Or.inr rfl

end Chart

/-- **The census of rows on the altitude carrier.** The carrier is an isolated orbit, a
closed band or a two-sided band, and carries the apex row, the apex row and one tied
perpendicular, the apex row and two tied perpendiculars, or two tied perpendiculars. -/
theorem altitudeCensus (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (clock : firstActive v = (L : WithTop ℝ)) {n : ℕ} (rows : Fin n → PhysicalRow v hv L hL)
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {K : Set Path} (hK : K ∈ carriers v L) (carried : Finset (Fin n))
    (hcarried : ∀ i, i ∈ carried ↔ Carries v L K (rows i).contact)
    (hex : ∃ i ∈ carried, AltitudeRow (rows i).row) :
    ∃ C : AltitudeOrbitData v L, K = altitudePhaseFamily C.kind L C.path ∧
      (C.kind = .isolated ∧ (∃ a, carried = {a} ∧ (rows a).row.owner = .apex) ∨
        C.kind = .halfBand ∧ (∃ a t, a ≠ t ∧ carried = {a, t} ∧ (rows a).row.owner = .apex ∧
          TiedPerpendicular (rows t).row) ∨
        C.kind = .signedBand ∧
          ((∃ a t u, a ≠ t ∧ a ≠ u ∧ t ≠ u ∧ carried = {a, t, u} ∧
              (rows a).row.owner = .apex ∧ TiedPerpendicular (rows t).row ∧
              TiedPerpendicular (rows u).row) ∨
            ∃ t u, t ≠ u ∧ carried = {t, u} ∧ TiedPerpendicular (rows t).row ∧
              TiedPerpendicular (rows u).row)) := by
  obtain ⟨i₀, hi₀, halt⟩ := hex
  obtain ⟨A, G, hA, hKG, -⟩ :=
    altitude_carrier hv hs hL clock (rows i₀) (proper i₀) halt hK ((hcarried i₀).mp hi₀)
  have fwd (i : Fin n) (hi : i ∈ carried) :
      ∃ r, Occurs A G r ∧ OnSegment A G r (rows i).contact :=
    onSegment_of_carries A G hv hKG ((hcarried i).mp hi)
  have bwd (r : ℝ) (hr : Occurs A G r) : ∃ i ∈ carried, OnSegment A G r (rows i).contact := by
    obtain ⟨i, h1, h2⟩ := exists_row_of_occurs A G hv hL hA clock census hKG hr
    exact ⟨i, (hcarried i).mpr h2, h1⟩
  have uniq {r : ℝ} {i j : Fin n} (hi : OnSegment A G r (rows i).contact)
      (hj : OnSegment A G r (rows j).contact) : i = j := by
    refine census.injOn (mem_univ i) (mem_univ j) ?_
    exact (smul_right_injective Point A.scale_pos.ne').image_injective (hi.trans hj.symm)
  have diff {r s : ℝ} {i j : Fin n} (hr : Occurs A G r) (hs : Occurs A G s) (rs : r ≠ s)
      (hi : OnSegment A G r (rows i).contact) (hj : OnSegment A G s (rows j).contact) :
      i ≠ j := by
    rintro rfl
    exact rs (end_segment_injective G hr.1 hs.1 (hi.symm.trans hj))
  have own {r : ℝ} {i : Fin n} (hr : Occurs A G r) (hi : OnSegment A G r (rows i).contact) :=
    row_of_onSegment A G (rows i) hA hr hi
  have list (rs : List ℝ) (only : ∀ r, Occurs A G r → r ∈ rs) (i : Fin n) (hi : i ∈ carried) :
      ∃ r ∈ rs, Occurs A G r ∧ OnSegment A G r (rows i).contact := by
    obtain ⟨r, hr, h⟩ := fwd i hi
    exact ⟨r, only r hr, hr, h⟩
  obtain ⟨G', k, hk, hG, iso, signed⟩ := exists_kind G
  have data : K = altitudePhaseFamily k L (altitudePath A G') := by
    rw [altitudePhaseFamily_eq hL hA hk, hKG, altitudeFamily, altitudeFamily, hG]
  refine ⟨altitudeOrbitData hv hL hA k hk, data, ?_⟩
  change k = .isolated ∧ _ ∨ k = .halfBand ∧ _ ∨ k = .signedBand ∧ _
  have n10 : (1 : ℝ) ≠ 0 := one_ne_zero
  have m10 : (-1 : ℝ) ≠ 0 := by norm_num
  have m11 : (-1 : ℝ) ≠ 1 := by norm_num
  have jk (h : ¬ (sqK G = 2 * pairing G ∧ sqJ G = 2 * pairing G)) :
      ActiveEdge A.vertices G.j.succ G.k.succ := by
    by_contra c
    exact h (ties_of_inactive G c)
  have occ0 (h : ActiveEdge A.vertices G.j.succ G.k.succ) : Occurs A G 0 :=
    ⟨Or.inl rfl, fun _ => h⟩
  have occP (t : sqK G = 2 * pairing G) : Occurs A G 1 :=
    ⟨Or.inr (Or.inl ⟨rfl, t⟩), fun c => absurd c n10⟩
  have occN (t : sqJ G = 2 * pairing G) : Occurs A G (-1) :=
    ⟨Or.inr (Or.inr ⟨rfl, t⟩), fun c => absurd c m10⟩
  have cases_of (r : ℝ) (hr : Occurs A G r) :
      (r = 0 ∧ ActiveEdge A.vertices G.j.succ G.k.succ) ∨ (r = 1 ∧ sqK G = 2 * pairing G) ∨
        (r = -1 ∧ sqJ G = 2 * pairing G) := by
    rcases hr.1 with h | h | h
    exacts [Or.inl ⟨h, hr.2 h⟩, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have half (s : ℝ) (s0 : s ≠ 0) (hs : Occurs A G s)
      (h : ActiveEdge A.vertices G.j.succ G.k.succ)
      (only : ∀ r, Occurs A G r → r ∈ [0, s]) :
      ∃ a t, a ≠ t ∧ carried = {a, t} ∧ (rows a).row.owner = .apex ∧
        TiedPerpendicular (rows t).row := by
    obtain ⟨a, ha, sa⟩ := bwd 0 (occ0 h)
    obtain ⟨t, ht, st⟩ := bwd s hs
    refine ⟨a, t, diff (occ0 h) hs s0.symm sa st, ?_, (own (occ0 h) sa).1 rfl,
      (own hs st).2 s0⟩
    ext i
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨r, hr, -, si⟩ := list _ only i hi
      rcases List.mem_pair.mp hr with rfl | rfl
      exacts [Or.inl (uniq si sa), Or.inr (uniq si st)]
    · rintro (rfl | rfl)
      exacts [ha, ht]
  by_cases tk : sqK G = 2 * pairing G <;> by_cases tj : sqJ G = 2 * pairing G
  · refine Or.inr (Or.inr ⟨signed.mpr ⟨tj, tk⟩, ?_⟩)
    obtain ⟨t, ht, st⟩ := bwd 1 (occP tk)
    obtain ⟨u, hu, su⟩ := bwd (-1) (occN tj)
    have tu := diff (occP tk) (occN tj) m11.symm st su
    by_cases h : ActiveEdge A.vertices G.j.succ G.k.succ
    · obtain ⟨a, ha, sa⟩ := bwd 0 (occ0 h)
      refine Or.inl ⟨a, t, u, diff (occ0 h) (occP tk) n10.symm sa st,
        diff (occ0 h) (occN tj) m10.symm sa su, tu, ?_, (own (occ0 h) sa).1 rfl,
        (own (occP tk) st).2 n10, (own (occN tj) su).2 m10⟩
      ext i
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        obtain ⟨r, hr, si⟩ := fwd i hi
        rcases cases_of r hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [Or.inl (uniq si sa), Or.inr (Or.inl (uniq si st)),
          Or.inr (Or.inr (uniq si su))]
      · rintro (rfl | rfl | rfl)
        exacts [ha, ht, hu]
    · refine Or.inr ⟨t, u, tu, ?_, (own (occP tk) st).2 n10, (own (occN tj) su).2 m10⟩
      ext i
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        obtain ⟨r, hr, si⟩ := fwd i hi
        rcases cases_of r hr with ⟨-, c⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [absurd c h, Or.inl (uniq si st), Or.inr (uniq si su)]
      · rintro (rfl | rfl)
        exacts [ht, hu]
  · have kind : k = .halfBand := by
      cases k
      · exact absurd tk (iso.mp rfl).2
      · rfl
      · exact absurd (signed.mp rfl).1 tj
    refine Or.inr (Or.inl ⟨kind, half 1 n10 (occP tk) (jk fun c => tj c.2) fun r hr => ?_⟩)
    rcases cases_of r hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, c⟩
    exacts [List.mem_cons_self .., List.mem_pair.mpr (Or.inr rfl), absurd c tj]
  · have kind : k = .halfBand := by
      cases k
      · exact absurd tj (iso.mp rfl).1
      · rfl
      · exact absurd (signed.mp rfl).2 tk
    refine Or.inr (Or.inl ⟨kind, half (-1) m10 (occN tj) (jk fun c => tk c.1) fun r hr => ?_⟩)
    rcases cases_of r hr with ⟨rfl, -⟩ | ⟨-, c⟩ | ⟨rfl, -⟩
    exacts [List.mem_cons_self .., absurd c tk, List.mem_pair.mpr (Or.inr rfl)]
  · refine Or.inl ⟨iso.mpr ⟨tj, tk⟩, ?_⟩
    have h := jk fun c => tk c.1
    obtain ⟨a, ha, sa⟩ := bwd 0 (occ0 h)
    refine ⟨a, ?_, (own (occ0 h) sa).1 rfl⟩
    ext i
    rw [Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨r, hr, si⟩ := fwd i hi
      rcases cases_of r hr with ⟨rfl, -⟩ | ⟨-, c⟩ | ⟨-, c⟩
      exacts [uniq si sa, absurd c tk, absurd c tj]
    · rintro rfl
      exact ha

end HearingTetrahedra.Wave.OrbitCover
