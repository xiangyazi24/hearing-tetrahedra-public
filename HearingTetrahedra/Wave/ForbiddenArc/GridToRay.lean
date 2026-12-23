import Mathlib.Tactic
import HearingTetrahedra.Wave.ForbiddenArc.ConeContact
import HearingTetrahedra.Wave.ForbiddenArc.ContactGlue

/-! # From scalar grid observations to a compressed ray

The input is a common limit polygonal path, not a curve of covectors. At
each retained time a nondegenerate interval in its local chart covers a
relative neighbourhood; at an end of a finite arc the interval may be
one-sided. Its measured axial coordinates and adjusted squared radius
are limits of the scalar observations of the grid. In the periodic case
charts cross the seam on the **unwrapped** time axis. No matching rule,
prior velocity selection or periodic velocity is assumed.
-/

noncomputable section

namespace HearingTetrahedra.Wave.ForbiddenArc

open CompressedRays TetraGram FourFacePaths
open Set Filter
open scoped Topology RealInnerProductSpace

/-- On the interval from `a` to `b` the function `f` is the affine interpolation of its
values at the two ends. -/
def LimitReading (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ k ∈ Icc (0 : ℝ) 1, f (a+k*(b-a))=f a+(f b-f a)*k

/-- Re-express the limiting interpolation in physical time. -/
theorem LimitReading.affine {f : ℝ → ℝ} {a b : ℝ} (h : LimitReading f a b)
    (hab : a < b) :
    ∃ A B : ℝ, ∀ t ∈ Icc a b, f t = A+B*t := by
  let B := (f b-f a)/(b-a)
  refine ⟨f a-B*a,B,?_⟩
  intro t ht
  have hd : 0 < b-a := sub_pos.mpr hab
  let k := (t-a)/(b-a)
  have hk : k ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
    (div_le_one hd).mpr (by linarith [ht.2])⟩
  have hz := h k hk
  have heq : a+k*(b-a) = t := by dsimp [k]; field_simp [hd.ne']; ring
  rw [heq] at hz
  rw [hz]
  dsimp [k,B]
  ring

/-- A limiting tetrahedral contact chart. The radius may be centred at
any point of the affine contact stratum; the offset to the anchor is an
axial vector. The support is not required to contain an ambient
neighbourhood at the endpoints of a finite arc. -/
structure ObservedContact (v : Tet) (J : Set ℝ) (x : ℝ → Point) (t : ℝ) where
  lo : ℝ
  hi : ℝ
  nontrivial : lo < hi
  anchor : t ∈ Icc lo hi
  within : Icc lo hi ⊆ J
  radius : ℝ
  positive : 0 < radius
  covers : ∀ u ∈ J, |u-t| < radius → u ∈ Icc lo hi
  origin : Point
  offset : x t - origin ∈ tangent v (x t)
  axial : ∀ w ∈ tangent v (x t), LimitReading (fun u => ⟪w,x u⟫) lo hi
  radial : LimitReading (fun u => ‖x u-origin‖^2-u^2) lo hi
  short : ∀ z ∈ Icc lo hi, ∀ u ∈ Icc lo hi, ‖x z-x u‖^2 ≤ (z-u)^2

/-- A chord tangent at arbitrarily small nonzero relative displacements.
Only spatial data are used; no ordinary phase is specified at contact. -/
def IncidentVelocity (J : Set ℝ) (x : ℝ → Point) (t : ℝ) (p : Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ z ∈ J, z ≠ t ∧ |z-t| < ε ∧ x z = x t+(z-t) • p

private theorem same_reading {v J x t} (c : ObservedContact v J x t) {p q}
    (hp : IncidentVelocity J x t p) (hq : IncidentVelocity J x t q) :
    ∀ w ∈ tangent v (x t), ⟪w,p⟫ = ⟪w,q⟫ := by
  intro w hw
  obtain ⟨A,B,H⟩ := (c.axial w hw).affine c.nontrivial
  have eval {d} (hd : IncidentVelocity J x t d) : ⟪w,d⟫ = B := by
    obtain ⟨z,hz,hne,hclose,hx⟩ := hd _ c.positive
    have h := H z (c.covers z hz hclose)
    change ⟪w,x z⟫ = A+B*z at h
    rw [hx,inner_add_right,real_inner_smul_right] at h
    have ht := H t c.anchor
    change ⟪w,x t⟫ = A+B*t at ht
    have expand : (z-t)*(⟪w,d⟫-B) = (⟪w,x t⟫+(z-t)*⟪w,d⟫-(A+B*z)) -
        (⟪w,x t⟫-(A+B*t)) := by ring
    have hmul : (z-t)*(⟪w,d⟫-B)=0 := by linarith only [expand, h, ht]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))
  exact (eval hp).trans (eval hq).symm

private theorem centered_radius {v J x t} (c : ObservedContact v J x t) :
    ∃ A B : ℝ, ∀ z ∈ Icc c.lo c.hi, ‖x z-x t‖^2-z^2 = A+B*z := by
  obtain ⟨A,B,H⟩ := c.radial.affine c.nontrivial
  let d := x t-c.origin
  obtain ⟨C,D,K⟩ := (c.axial d c.offset).affine c.nontrivial
  refine ⟨A+‖d‖^2+2*⟪d,c.origin⟫-2*C,B-2*D,?_⟩
  intro z hz
  have E : x z-x t=(x z-c.origin)-d := by dsimp [d]; abel
  have hh := H z hz
  have kk := K z hz
  change ‖x z-c.origin‖^2-z^2 = A+B*z at hh
  change ⟪d,x z⟫=C+D*z at kk
  rw [E,norm_sub_sq_real,← real_inner_comm (x z-c.origin) d,inner_sub_right]
  linarith

private theorem blend_mem {a b s t k : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hk : k ∈ Icc (0 : ℝ) 1) :
    s+k*(t-s) ∈ Icc a b := by
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  obtain ⟨hk₁,hk₂⟩ := hk
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hk₂),
      mul_nonneg (sub_nonneg.mpr ht₁) hk₁]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs₂) (sub_nonneg.mpr hk₂),
      mul_nonneg (sub_nonneg.mpr ht₂) hk₁]

private theorem small_blend (a b ε : ℝ) (hne : b ≠ a) (hε : 0 < ε) :
    ∃ k ∈ Icc (0 : ℝ) 1, 0 < k ∧ |k*(b-a)| < ε := by
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  let k := min 1 (ε/(2*|b-a|))
  have hp : 0 < k := lt_min (by norm_num) (div_pos hε (by positivity))
  have hle := (le_div_iff₀ (by positivity : 0 < 2*|b-a|)).mp
    (min_le_right (1 : ℝ) (ε/(2*|b-a|)))
  refine ⟨k,⟨hp.le,min_le_left _ _⟩,hp,?_⟩
  rw [abs_mul,abs_of_pos hp]
  change k*(2*|b-a|) ≤ ε at hle
  nlinarith only [hle,hε]

/-- One nonempty signed chord gives a unit spatial velocity on its entire
closed range. This is also valid when the contact is an endpoint. -/
private theorem unit_chord {v J x t} (c : ObservedContact v J x t)
    {b : ℝ} (hb : b ∈ Icc c.lo c.hi) (hne : b ≠ t) :
    ∃ p : Point, ‖p‖^2=1 ∧
      ∀ z ∈ Icc (min t b) (max t b), x z=x t+(z-t) • p := by
  let T := b-t
  let y := fun k : ℝ => x (t+k*T)-x t
  have hT : T ≠ 0 := sub_ne_zero.mpr hne
  have atTime (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) :
      t+k*T ∈ Icc c.lo c.hi := blend_mem c.anchor hb hk
  obtain ⟨A,B,H⟩ := centered_radius c
  have rad (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) :
      ‖(0:ℝ)+k • (0:ℝ)‖^2+‖y k‖^2-(t+k*T)^2 =
        (A+B*t)+(B*T)*k := by
    have hh := H _ (atTime k ⟨hk,hk'⟩)
    simp only [y,smul_zero,add_zero,norm_zero,zero_pow (by decide : 2≠0),zero_add]
    linarith only [hh,show A+B*(t+k*T)=(A+B*t)+(B*T)*k by ring]
  have lip (k l : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1) :
      (k-l)^2*‖(0:ℝ)‖^2+‖y k-y l‖^2 ≤ (k-l)^2*T^2 := by
    have h := c.short _ (atTime k ⟨hk,hk'⟩) _ (atTime l ⟨hl,hl'⟩)
    have hp : (t+k*T-(t+l*T))^2=(k-l)^2*T^2 := by ring
    have hy : y k-y l=x (t+k*T)-x (t+l*T) := by dsimp [y]; abel
    rw [hy]
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,hp] using h
  obtain ⟨_,hline,hu⟩ := cone_contact_segment (0:ℝ) 0 y t T _ _
    (by simp [y]) rad lip
  have hun : ‖y 1‖^2=T^2 := by simpa using hu
  let p := T⁻¹ • y 1
  refine ⟨p,?_,?_⟩
  · dsimp only [p]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hun]
    field_simp [hT]
  intro z hz
  let k := (z-t)/T
  have hk : k ∈ Icc (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right h.le,max_eq_left h.le] at hz
      refine ⟨div_nonneg_of_nonpos (by linarith [hz.2]) (by dsimp [T]; linarith),
        (div_le_iff_of_neg (show T<0 by dsimp [T]; linarith)).mpr ?_⟩
      dsimp [T]; linarith [hz.1]
    · rw [min_eq_left h.le,max_eq_right h.le] at hz
      refine ⟨div_nonneg (by linarith [hz.1]) (by dsimp [T]; linarith),
        (div_le_one (show 0<T by dsimp [T]; linarith)).mpr ?_⟩
      dsimp [T]; linarith [hz.2]
  have htime : t+k*T=z := by dsimp [k]; field_simp [hT]; ring
  have eq := hline k hk.1 hk.2
  change x (t+k*T)-x t=k • y 1 at eq
  rw [htime] at eq
  rw [show (z-t) • p = k • y 1 by dsimp [k,p]; rw [smul_smul,div_eq_mul_inv]]
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

/-- Any point of a nondegenerate straight chord, including its ends,
has that velocity as an incident velocity. -/
private theorem incident_on_chord {J : Set ℝ} {x : ℝ → Point} {a b t z : ℝ}
    {p : Point} (hab : a < b) (hin : Icc a b ⊆ J) (hz : z ∈ Icc a b)
    (line : ∀ u ∈ Icc a b, x u=x t+(u-t) • p) :
    IncidentVelocity J x z p := by
  intro ε hε
  have endpt : ∃ e ∈ Icc a b, e ≠ z := by
    by_cases same : a=z
    · exact ⟨b,⟨hab.le,le_rfl⟩,by linarith⟩
    · exact ⟨a,⟨le_rfl,hab.le⟩,same⟩
  obtain ⟨e,he,hne⟩ := endpt
  obtain ⟨k,hk,hpos,hsmall⟩ := small_blend z e ε hne hε
  let u := z+k*(e-z)
  have hu : u ∈ Icc a b := blend_mem hz he hk
  have ud : u-z=k*(e-z) := by dsimp [u]; ring
  refine ⟨u,hin hu,?_,by simpa [ud] using hsmall,?_⟩
  · exact fun H => (mul_ne_zero hpos.ne' (sub_ne_zero.mpr hne))
      (ud.symm.trans (sub_eq_zero.mpr H))
  · rw [line _ hu,line _ hz,add_assoc,← add_smul]
    congr 2; ring

private structure SpatialPair (J : Set ℝ) (x : ℝ → Point) (t : ℝ) where
  left : Point
  right : Point
  left_unit : ‖left‖^2=1
  right_unit : ‖right‖^2=1
  left_incident : IncidentVelocity J x t left
  right_incident : IncidentVelocity J x t right
  near : ∀ᶠ z in 𝓝[J] t,
    (x z = x t+(z-t) • left ∧ IncidentVelocity J x z left) ∨
    (x z = x t+(z-t) • right ∧ IncidentVelocity J x z right)

private theorem spatial_pair {v J x t} (c : ObservedContact v J x t) :
    Nonempty (SpatialPair J x t) := by
  let l := c.lo
  let r := c.hi
  have hlr : l < r := c.nontrivial
  have hlt : l ≤ t := c.anchor.1
  have htr : t ≤ r := c.anchor.2
  have lmem : l ∈ Icc l r := ⟨le_rfl,hlr.le⟩
  have rmem : r ∈ Icc l r := ⟨hlr.le,le_rfl⟩
  have make (a b : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
      (na : a ≠ t) (nb : b ≠ t)
      (cov : ∀ z ∈ Icc l r,
        z ∈ Icc (min t a) (max t a) ∨ z ∈ Icc (min t b) (max t b)) :
      Nonempty (SpatialPair J x t) := by
    obtain ⟨p,hp,lp⟩ := unit_chord c ha na
    obtain ⟨q,hq,lq⟩ := unit_chord c hb nb
    have aux (e : ℝ) (he : e ∈ Icc l r) (ne : e ≠ t) (v' : Point)
        (line : ∀ z ∈ Icc (min t e) (max t e), x z=x t+(z-t) • v') :
        ∀ z ∈ Icc (min t e) (max t e), IncidentVelocity J x z v' := by
      intro z hz
      apply incident_on_chord (t := t) (p := v') (line := line) (hz := hz)
      · rcases lt_or_gt_of_ne ne with h|h
        · simpa [min_eq_right h.le,max_eq_left h.le] using h
        · simpa [min_eq_left h.le,max_eq_right h.le] using h
      · intro z hz
        exact c.within ⟨(le_min hlt he.1).trans hz.1,
          hz.2.trans (max_le htr he.2)⟩
    have ta : t ∈ Icc (min t a) (max t a) := ⟨min_le_left _ _,le_max_left _ _⟩
    have tb : t ∈ Icc (min t b) (max t b) := ⟨min_le_left _ _,le_max_left _ _⟩
    refine ⟨⟨p,q,hp,hq,aux _ ha na p lp _ ta,aux _ hb nb q lq _ tb,?_⟩⟩
    have nbhd : {z : ℝ | |z-t| < c.radius} ∈ 𝓝[J] t := by
      apply mem_nhdsWithin_of_mem_nhds
      simpa only [Metric.ball,Real.dist_eq] using Metric.ball_mem_nhds t c.positive
    filter_upwards [nbhd,self_mem_nhdsWithin] with z hz hzJ
    rcases cov z (c.covers z hzJ hz) with h|h
    · exact Or.inl ⟨lp z h,aux _ ha na p lp _ h⟩
    · exact Or.inr ⟨lq z h,aux _ hb nb q lq _ h⟩
  by_cases lt' : l=t
  · apply make r r rmem rmem (by linarith) (by linarith)
    intro z hz
    exact Or.inl (by simpa [← lt',min_eq_left hlr.le,max_eq_right hlr.le] using hz)
  by_cases rt' : r=t
  · apply make l l lmem lmem lt' lt'
    intro z hz
    exact Or.inl (by simpa [← rt',min_eq_right hlr.le,max_eq_left hlr.le] using hz)
  apply make l r lmem rmem lt' rt'
  intro z hz
  rcases le_total z t with h|h
  · left; simpa [min_eq_right hlt,max_eq_left hlt] using
      (show z ∈ Icc l t from ⟨hz.1,h⟩)
  · right; simpa [min_eq_left htr,max_eq_right htr] using
      (show z ∈ Icc t r from ⟨h,hz.2⟩)
private def chosenDirection (J : Set ℝ) (x : ℝ → Point) (t : ℝ) : Point := by
  classical
  exact if h : ∃ p : Point, ‖p‖^2=1 ∧ IncidentVelocity J x t p then h.choose else axis 1

private theorem chosen_unit (J : Set ℝ) (x : ℝ → Point) (t : ℝ) :
    ‖chosenDirection J x t‖^2=1 := by
  classical
  unfold chosenDirection
  split
  next h => exact h.choose_spec.1
  next => rw [axis_norm_sq]; norm_num

private theorem chosen_incident {v J x t} (c : ObservedContact v J x t) :
    IncidentVelocity J x t (chosenDirection J x t) := by
  classical
  obtain ⟨q⟩ := spatial_pair c
  have H : ∃ p : Point, ‖p‖^2=1 ∧ IncidentVelocity J x t p :=
    ⟨q.left,q.left_unit,q.left_incident⟩
  unfold chosenDirection
  rw [dif_pos H]
  exact H.choose_spec.2

/-- The geometric lift is defined solely from the spatial path. The fallback
outside the time domain has no bearing on the interval predicate. -/
def limitRay (v : Tet) (J : Set ℝ) (x : ℝ → Point) (hx : ∀ t, Inside v (x t))
    (t : ℝ) : Phase v :=
  piChar (physicalUnitLift v x (chosenDirection J x) hx (chosen_unit J x) t)

private def sideLift {v : Tet} {x : ℝ → Point} (hx : ∀ t, Inside v (x t))
    (t : ℝ) (p : Point) (hu : ‖p‖^2=1) : Shell v :=
  physicalUnitLift v x (fun _ => p) hx (fun _ => hu) t

private theorem side_proj {v J x t} (c : ObservedContact v J x t)
    (hx : ∀ t, Inside v (x t)) {p : Point} (hu : ‖p‖^2=1)
    (hp : IncidentVelocity J x t p) :
    piChar (sideLift hx t p hu)=limitRay v J x hx t := by
  apply Quotient.sound
  exact ⟨rfl,rfl,rfl,same_reading c hp (chosen_incident c)⟩

private theorem side_straight {v : Tet} {x : ℝ → Point} (hx : ∀ t, Inside v (x t))
    {p : Point} (hu : ‖p‖^2=1) (s u : ℝ)
    (line : x (-2*u)=x (-2*s)+((-2*u)-(-2*s)) • p) :
    (sideLift hx (-2*u) p hu).val=straight (sideLift hx (-2*s) p hu).val (u-s) := by
  apply Prod.ext
  · apply Prod.ext
    · change x (-2*u) = x (-2*s) + (u-s) • ((-2:ℝ) • p)
      rw [line,smul_smul,show -2*u- -2*s=(u-s)*(-2) by ring]
    · change -2*u = -2*s + (u-s)*(2*(-1))
      ring
  · apply Prod.ext
    · change p = p+(u-s) • (0:Point)
      simp
    · change (-1:ℝ) = -1+(u-s)*0
      ring

/-- Assemble the two shell germs at a Hamilton time directly from the
common scalar limit. Equality at neighbouring times follows from the axial
tests at those times, even if the arbitrary incident directions differ. -/
def localHamiltonJoinOfReadings {v : Tet} {J I : Set ℝ} {x : ℝ → Point}
    (hx : ∀ t, Inside v (x t)) (charts : ∀ t ∈ J, ObservedContact v J x t)
    (hm : MapsTo (fun s : ℝ => -2*s) I J) {s : ℝ} (hs : s ∈ I) :
    LocalHamiltonJoin v I (fun u => limitRay v J x hx (-2*u)) s := by
  let c := charts (-2*s) (hm hs)
  let p := Classical.choice (spatial_pair c)
  refine ⟨sideLift hx _ _ p.left_unit,sideLift hx _ _ p.right_unit,
    side_proj c hx _ p.left_incident,side_proj c hx _ p.right_incident,?_⟩
  have hc : Continuous (fun u : ℝ => -2*u) := by fun_prop
  have ht : Tendsto (fun u : ℝ => -2*u) (𝓝[I] s) (𝓝[J] (-2*s)) :=
    hc.continuousWithinAt.tendsto_nhdsWithin hm
  filter_upwards [ht p.near,self_mem_nhdsWithin] with u hu huI
  rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨sideLift hx _ _ p.left_unit,side_straight hx _ s u h₁,
      side_proj (charts _ (hm huI)) hx _ h₂⟩
  · exact Or.inr ⟨sideLift hx _ _ p.right_unit,side_straight hx _ s u h₁,
      side_proj (charts _ (hm huI)) hx _ h₂⟩

private theorem shift_incident {x : ℝ → Point} {t T : ℝ} {p : Point}
    (h : Function.Periodic x T) (hp : IncidentVelocity univ x t p) :
    IncidentVelocity univ x (t+T) p := by
  intro ε he
  obtain ⟨z,_,hne,hsmall,hz⟩ := hp ε he
  have hdiff : z+T-(t+T)=z-t := by ring
  refine ⟨z+T,mem_univ _,fun H => hne (add_right_cancel H),?_,?_⟩
  · simpa only [hdiff] using hsmall
  · rw [h z,h t,hdiff,hz]

/-- Periodic *position* is sufficient. The selected ordinary velocities
need not be periodic at reflected or diffracted contacts: equality after
time shift is proved in the compressed fibre using translated incidents. -/
theorem normalized_covariant_of_grid_readings {v : Tet} {x : ℝ → Point}
    (hx : ∀ t, Inside v (x t)) (charts : ∀ t : ℝ, ObservedContact v univ x t)
    {T : ℝ} (period : Function.Periodic x T) :
    Normalized v (limitRay v univ x hx) ∧ Covariant (limitRay v univ x hx) T := by
  constructor
  · apply normalized_of_local_hamilton_joins
    · intro t; exact ⟨rfl,rfl⟩
    · intro s
      exact localHamiltonJoinOfReadings hx (fun t _ => charts t)
        (fun _ _ => mem_univ _) (mem_univ s)
  · intro t
    apply Quotient.sound
    refine ⟨period t,rfl,rfl,?_⟩
    exact same_reading (charts (t+T)) (chosen_incident (charts (t+T)))
      (shift_incident period (chosen_incident (charts t)))

end HearingTetrahedra.Wave.ForbiddenArc
