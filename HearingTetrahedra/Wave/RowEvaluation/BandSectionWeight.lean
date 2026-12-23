import HearingTetrahedra.Wave.RowEvaluation.BandNeighbour
import HearingTetrahedra.Wave.RowEvaluation.BandPieceSum
import HearingTetrahedra.Wave.RowEvaluation.BandRemainderTrace
import HearingTetrahedra.Wave.RowEvaluation.BandSectionCoord

/-!
# The remainder of a band in frames along its members

The selected weight of a carrier minus its end sections is, near a tuple of a member and in frames
along this member, the law of the delays times one minus the weights of the two ends of the strip.
Near the tuples of the members in the plateau of an end it vanishes.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology ContDiff

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {κ : Type*} {L width : ℝ} {z : κ → ℝ → Path} {m : ℕ}

/-- The end of a gap is the next mark, up to a period. -/
theorem exists_next_mark {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L) (j : Fin (m + 1)) :
    ∃ r : ℤ, markTime t j + t j = markTime t (j + 1) + r * L ∧
      ∀ a : Fin (m + 1) → ℝ, (if j = Fin.last m then a 0 + L else a (j + 1)) =
        a (j + 1) + r * L := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · refine ⟨0, ?_, fun a => ?_⟩
    · rw [Fin.coeSucc_eq_succ, markTime_succ_eq]
      simp
    · rw [if_neg (Fin.castSucc_lt_last i).ne]
      simp
  · refine ⟨1, ?_, fun a => ?_⟩
    · rw [markTime_last_eq, Fin.last_add_one, markTime_zero_eq, hL]
      simp
    · rw [if_pos rfl, Fin.last_add_one]
      simp

section Terms

variable {T : κ × Bool → ℝ} {τ r₀ c ρ : ℝ}

open Classical in
/-- The weight of an end section at one mark, in real coordinates of all marks. -/
theorem EndPlace.weight_eq_term (hz : DirectedBand v L width z)
    (hS : SectionScale L width z T τ r₀ c ρ) {α : κ × Bool} {η₀ inner outer : ℝ}
    {X : RaySection v L} {P : SectionProfile}
    (h : EndPlace v L width z α.1 α.2 (T α) τ r₀ c η₀ X P inner outer) (hc : 2 * c ≤ width)
    {i : κ} {Y S : ℝ} (hY : Y ∈ Icc 0 width) {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L)
    {j : Fin (m + 1)} (ht : t j ∈ Icc 0 c) {a : Fin (m + 1) → ℝ} {V : ℝ} {u : Fin (m + 1) → Point}
    (ha : ∀ l, |a l - (S + markTime t l)| ≤ c) (hV : |V - Y| ≤ c)
    (h1 : i = α.1 → |Y - bandEnd width α.2| ≤ ρ → ∀ (l : Fin (m + 1)) (k : ℤ),
      |S + markTime t l - T α - k * L| ≤ ρ + c → P.along (u l) = a l - T α - k * L)
    (h2 : i = α.1 → |Y - bandEnd width α.2| ≤ ρ → ∀ k : ℤ,
      |S + markTime t j - T α - k * L| ≤ ρ → P.across (u j) = endDistance width α.2 V) :
    (if StaysClose L width z T r₀ α i Y (S + markTime t j) then P.weight (u j, u (j + 1)) else 0) =
      if i = α.1 then periodizedIncrement (h.stripEnd hc).step L (a j)
        (if j = Fin.last m then a 0 + L else a (j + 1)) 0 *
          P.profile (endDistance width α.2 V) else 0 := by
  obtain ⟨hH, hl, hr⟩ := h.stripEnd_step hc
  obtain ⟨r, hr1, hr2⟩ := exists_next_mark hL j
  rw [hr2]
  refine h.weight_eq_increment hz hS hH hl hr (B₀ := S + markTime t j + t j) hY
    (by linarith [ht.1]) (by linarith [ht.2]) (ha j) ?_ hV fun hi hYe k hk => ?_
  · have h3 := ha (j + 1)
    rwa [show a (j + 1) + r * L - (S + markTime t j + t j) =
      a (j + 1) - (S + markTime t (j + 1)) by rw [add_assoc, hr1]; ring]
  · refine ⟨h1 hi hYe j k (by linarith [hS.size_pos]), ?_, h2 hi hYe k hk⟩
    rw [h1 hi hYe (j + 1) (k - r) ?_]
    · push_cast
      ring
    · have h3 : S + markTime t (j + 1) - T α - ((k - r : ℤ) : ℝ) * L =
          (S + markTime t j - T α - k * L) + t j := by
        push_cast
        linear_combination -hr1
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]

end Terms

/-- The coordinates of a point of the strip. -/
theorem stripPoint_coord (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (S Y : ℝ) :
    ⟪stripPoint E p S Y - p, E 0⟫ = S ∧ ⟪stripPoint E p S Y - p, E 1⟫ = Y := by
  have h (i : Fin 3) : ⟪E i, E i⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, E.orthonormal.1 i]
    norm_num
  have h1 : stripPoint E p S Y - p = S • E 0 + Y • E 1 := by
    rw [stripPoint]
    abel
  have h01 : ⟪E 0, E 1⟫ = (0 : ℝ) := E.orthonormal.2 (by decide)
  have h10 : ⟪E 1, E 0⟫ = (0 : ℝ) := E.orthonormal.2 (by decide)
  constructor
  · rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h, h10]
    ring
  · rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h, h01]
    ring

/-- The first coordinate of the next mark after the closing motion. -/
theorem IsGlide.along_closedMotions {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point}
    {p : Point} (h : IsGlide G E p L) (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    ⟪closedMotions m G j (x (j + 1)) - p, E 0⟫ =
      if j = Fin.last m then ⟪x 0 - p, E 0⟫ + L else ⟪x (j + 1) - p, E 0⟫ := by
  by_cases hj : j = Fin.last m
  · subst hj
    rw [if_pos rfl, closedMotions_last, Fin.last_add_one]
    have h1 : G (x 0) - p = G.linearIsometryEquiv (x 0 - p) + L • E 0 := by
      have h2 := motion_add G p (x 0 - p)
      rw [add_sub_cancel, h.base] at h2
      rw [h2]
      abel
    have h2 : ⟪G.linearIsometryEquiv (x 0 - p), E 0⟫ = ⟪x 0 - p, E 0⟫ := by
      conv_lhs => rw [← h.along]
      exact G.linearIsometryEquiv.inner_map_map _ _
    rw [h1, inner_add_left, h2, real_inner_smul_left, real_inner_self_eq_norm_sq,
      E.orthonormal.1 0]
    ring
  · rw [if_neg hj, closedMotions, if_neg hj]
    rfl

section Remainder

variable [Fintype κ] {T : κ × Bool → ℝ} {τ r₀ c ρ ε : ℝ} {K : Set Path}
  {X : κ × Bool → RaySection v L} {P : κ × Bool → SectionProfile}
  {inner outer η₀ : κ × Bool → ℝ} {θ : (Fin (m + 2) → ℝ) → ℝ} {A : MarkedPoint (m + 1) → ℝ}
  {w : κ × Bool → Fin (m + 2) → MarkedPoint (m + 1) → ℝ}

open Classical in
/-- **The remainder near a tuple of a member.** -/
theorem eventually_sectionRemainder (hz : DirectedBand v L width z)
    (h : ∀ α, EndPlace v L width z α.1 α.2 (T α) τ r₀ c (η₀ α) (X α) (P α) (inner α) (outer α))
    (hA : Selects v L K θ A) (hw : ∀ α j, (X α).Realizes ε (rotatedLaw θ j) (w α j))
    {i : κ} {Y S : ℝ} (hY : Y ∈ Icc 0 width) (hK : timeShift (z i Y) S ∈ K)
    {t : Fin (m + 2) → ℝ} (hL : ∑ j, t j = L) (htθ : t ∈ tsupport θ)
    (ht : ∀ α j, t j ∈ Icc 0 (η₀ α)) :
    ∀ᶠ u in 𝓝 ((fun l => timeShift (z i Y) S (markTime t l), t) : MarkedPoint (m + 1)),
      sectionRemainder A θ w u = θ u.2 * (1 - ∑ α, ∑ j,
        if StaysClose L width z T r₀ α i Y (S + markTime t j) then
          (P α).weight (u.1 j, u.1 (j + 1)) else 0) := by
  have h1 := hA.one (fun l => timeShift (z i Y) S (markTime t l), t)
    ⟨htθ, hL, _, hK, fun _ => rfl⟩
  have h2 (α) (j) := (h α).realized_germ hz (hw α j) (i := i) hY S hL (ht α j)
  filter_upwards [h1, eventually_all.mpr fun α => eventually_all.mpr (h2 α)] with u h3 h4
  have h5 : ∑ α, ∑ j, w α j (rotate j u) = θ u.2 * ∑ α, ∑ j,
      if StaysClose L width z T r₀ α i Y (S + markTime t j) then
        (P α).weight (u.1 j, u.1 (j + 1)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h4 α j]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [sectionRemainder, h5, h3, Pi.one_apply]
  ring

/-- **The remainder in frames along a member.** -/
theorem eventually_sectionRemainder_frames (hv : AffineIndependent ℝ v)
    (hz : DirectedBand v L width z) (hS : SectionScale L width z T τ r₀ c ρ)
    (h : ∀ α, EndPlace v L width z α.1 α.2 (T α) τ r₀ c (η₀ α) (X α) (P α) (inner α) (outer α))
    (hc : 2 * c ≤ width)
    (hA : Selects v L K θ A) (hw : ∀ α j, (X α).Realizes ε (rotatedLaw θ j) (w α j))
    {i : κ} {Y S : ℝ} (hY : Y ∈ Ioo 0 width) (hK : timeShift (z i Y) S ∈ K)
    {t : Fin (m + 2) → ℝ} (hL : ∑ j, t j = L) (htθ : t ∈ tsupport θ)
    (ht : ∀ α j, t j ∈ Icc 0 (η₀ α)) (htc : ∀ j, 0 < t j ∧ t j ≤ c)
    (hgap : ∀ j, ∃ (q : Point) (R : ℝ), ChartBall v q R ∧ ∀ s ∈ Icc 0 (t j),
      timeShift (z i Y) S (markTime t j + s) ∈ Metric.ball q R)
    {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
    (hG : IsGlide G E p L) {d : Fin (m + 2) → Point} {M H : Fin (m + 2) → Point ≃ᵃⁱ[ℝ] Point}
    (hH : MemberFrames v E p S Y t (timeShift (z i Y) S)
      (fun β => timeShift (z i (Y + β)) S) d M H) :
    ∀ᶠ ζ' in 𝓝 (stripTuple E p S Y t),
      sectionRemainder A θ w (fun j => H j (ζ'.1 j), ζ'.2) =
        θ ζ'.2 * stripWeight (fun b : Bool => (h (i, b)).stripEnd hc) G E p L ζ'.1 := by
  classical
  have hY' : Y ∈ Icc 0 width := ⟨hY.1.le, hY.2.le⟩
  have hc0 := hS.size_pos
  have hρτ : ρ + c < τ := by linarith [hS.fine]
  have hphys : (fun j => H j ((stripTuple E p S Y t).1 j)) =
      fun j => timeShift (z i Y) S (markTime t j) := funext fun j => (hH.frame j).1
  have hmove := (continuous_moveMarks H).tendsto (stripTuple E p S Y t)
  rw [hphys] at hmove
  have h1 := hmove.eventually
    (eventually_sectionRemainder hz h hA hw hY' hK hL htθ ht)
  have hcoord (q : Fin 3) (a : ℝ) (l : Fin (m + 2))
      (ha : ⟪stripPoint E p (S + markTime t l) Y - p, E q⟫ = a) :
      ∀ᶠ ζ' : MarkedPoint (m + 1) in 𝓝 (stripTuple E p S Y t), |⟪ζ'.1 l - p, E q⟫ - a| ≤ c := by
    have hcont : Continuous fun ζ' : MarkedPoint (m + 1) => |⟪ζ'.1 l - p, E q⟫ - a| := by
      fun_prop
    refine (hcont.tendsto (stripTuple E p S Y t)).eventually (ge_mem_nhds ?_)
    change |⟪stripPoint E p (S + markTime t l) Y - p, E q⟫ - a| < c
    rw [ha, sub_self, abs_zero]
    exact hc0
  have h2 := eventually_all.mpr fun l => hcoord 0 _ l (stripPoint_coord E p (S + markTime t l) Y).1
  have h3 := eventually_all.mpr fun l => hcoord 1 _ l (stripPoint_coord E p (S + markTime t l) Y).2
  filter_upwards [h1, h2, h3] with ζ' h4 h5 h6
  rw [h4]
  congr 1
  rw [stripWeight]
  congr 1
  -- the coordinates of the section in the frames
  have hmove (l : Fin (m + 2)) : H l (ζ'.1 l) - z i Y (S + markTime t l) =
      (H l).linearIsometryEquiv (ζ'.1 l - stripPoint E p (S + markTime t l) Y) := by
    have h7 := motion_add (H l) (stripPoint E p (S + markTime t l) Y)
      (ζ'.1 l - stripPoint E p (S + markTime t l) Y)
    rw [add_sub_cancel, (hH.frame l).1, timeShift_apply, add_comm _ S] at h7
    rw [h7, add_sub_cancel_left]
  have hterm (α : κ × Bool) (j : Fin (m + 2)) :
      (if StaysClose L width z T r₀ α i Y (S + markTime t j) then
        (P α).weight (H j (ζ'.1 j), H (j + 1) (ζ'.1 (j + 1))) else 0) =
      if i = α.1 then periodizedIncrement ((h α).stripEnd hc).step L ⟪ζ'.1 j - p, E 0⟫
        ⟪closedMotions (m + 1) G j (ζ'.1 (j + 1)) - p, E 0⟫ 0 *
          (P α).profile (endDistance width α.2 ⟪ζ'.1 j - p, E 1⟫) else 0 := by
    rw [hG.along_closedMotions]
    refine (h α).weight_eq_term hz hS hc hY' hL (a := fun l => ⟪ζ'.1 l - p, E 0⟫)
      (u := fun l => H l (ζ'.1 l)) ⟨(htc j).1.le, (htc j).2⟩ h5 (h6 j) ?_ ?_
    · intro hi hYe l k hk
      subst hi
      have hYτ : |Y - bandEnd width α.2| ≤ τ := by linarith
      have h7 := (h α).leaves hz (S := S) hY' hYτ (t := markTime t l) (hk.trans_lt hρτ)
      have h8 := (hH.frame l).2.trans ((hH.leaves l).unique h7)
      rw [(h α).along_eq hz hY' hYτ (hk.trans hρτ.le), hmove, ← h8,
        LinearIsometryEquiv.inner_map_map]
      have h9 := (stripPoint_coord E p (S + markTime t l) Y).1
      rw [show ζ'.1 l - stripPoint E p (S + markTime t l) Y =
        (ζ'.1 l - p) - (stripPoint E p (S + markTime t l) Y - p) by abel, inner_sub_left, h9]
      ring
    · intro hi hYe k hk
      subst hi
      have hYτ : |Y - bandEnd width α.2| < τ := by linarith
      have hkτ : |S + markTime t j - T α - k * L| ≤ τ := by linarith
      have hin (l) : 0 < bary v l (timeShift (z α.1 Y) S (markTime t j)) := by
        rw [timeShift_apply, add_comm]
        exact ((h α).position hz hY' hYτ.le hkτ).2 l
      have h7 := (h α).transverse hz hY hYτ hkτ
        (hH.neighbour hv hz hY (fun j => (htc j).1) hgap j hin)
      have h8 : (P α).frame 1 = endSign α.2 • (H j).linearIsometryEquiv (E 1) := by
        rw [h7, smul_smul]
        cases α.2 <;> simp [endSign]
      rw [(h α).across_eq hz hY' hYτ.le hkτ, hmove, h8, real_inner_smul_right,
        LinearIsometryEquiv.inner_map_map]
      have h9 := (stripPoint_coord E p (S + markTime t j) Y).2
      rw [show ζ'.1 j - stripPoint E p (S + markTime t j) Y =
        (ζ'.1 j - p) - (stripPoint E p (S + markTime t j) Y - p) by abel, inner_sub_left, h9,
        ← endDistance_add]
      congr 1
      ring
  simp only [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ hi' =>
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => if_neg (Ne.symm hi')]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos rfl]
  rfl

/-- **The remainder vanishes near the members in the plateau of an end.** -/
theorem eventually_sectionRemainder_eq_zero (hz : DirectedBand v L width z)
    (hS : SectionScale L width z T τ r₀ c ρ)
    (h : ∀ α, EndPlace v L width z α.1 α.2 (T α) τ r₀ c (η₀ α) (X α) (P α) (inner α) (outer α))
    (hc : 2 * c ≤ width)
    (hA : Selects v L K θ A) (hw : ∀ α j, (X α).Realizes ε (rotatedLaw θ j) (w α j))
    {i : κ} {Y S : ℝ} (hY : Y ∈ Icc 0 width) (hK : timeShift (z i Y) S ∈ K)
    {t : Fin (m + 2) → ℝ} (hL : ∑ j, t j = L) (htθ : t ∈ tsupport θ)
    (ht : ∀ α j, t j ∈ Icc 0 (η₀ α)) (htc : ∀ j, 0 < t j ∧ t j ≤ c) {b : Bool}
    (hb : endDistance width b Y < inner (i, b))
    (hb' : outer (i, !b) < endDistance width (!b) Y) :
    sectionRemainder A θ w
      =ᶠ[𝓝 ((fun l => timeShift (z i Y) S (markTime t l), t) : MarkedPoint (m + 1))] 0 := by
  classical
  have hc0 := hS.size_pos
  have hρτ : ρ + c < τ := by linarith [hS.fine]
  have hd0 (b : Bool) : 0 ≤ endDistance width b Y := by
    rw [endDistance_eq_abs hY]
    exact abs_nonneg _
  set e : ℝ := min c (min (inner (i, b) - endDistance width b Y)
    (endDistance width (!b) Y - outer (i, !b))) with he
  have he0 : 0 < e := lt_min hc0 (lt_min (sub_pos.mpr hb) (sub_pos.mpr hb'))
  have he1 : e ≤ c := min_le_left _ _
  have he2 : e ≤ inner (i, b) - endDistance width b Y :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ endDistance width (!b) Y - outer (i, !b) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set ζ : MarkedPoint (m + 1) := (fun l => timeShift (z i Y) S (markTime t l), t) with hζ
  have hcoord (α : κ × Bool) (q : Fin 3) (l : Fin (m + 2)) :
      ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 ζ,
        |⟪u.1 l - z i Y (S + markTime t l), (P α).frame q⟫| < e := by
    have hcont : Continuous fun u : MarkedPoint (m + 1) =>
        |⟪u.1 l - z i Y (S + markTime t l), (P α).frame q⟫| := by
      fun_prop
    refine (hcont.tendsto ζ).eventually (gt_mem_nhds ?_)
    have h1 : ζ.1 l = z i Y (S + markTime t l) := by
      change timeShift (z i Y) S (markTime t l) = _
      rw [timeShift_apply, add_comm]
    beta_reduce
    rw [h1, sub_self, inner_zero_left, abs_zero]
    exact he0
  have h2 := eventually_all.mpr fun α => eventually_all.mpr fun q =>
    eventually_all.mpr fun l => hcoord α q l
  filter_upwards [eventually_sectionRemainder hz h hA hw hY hK hL htθ ht, h2] with u h3 h4
  let a (α : κ × Bool) (l : Fin (m + 2)) : ℝ :=
    S + markTime t l + ⟪u.1 l - z i Y (S + markTime t l), (P α).frame 0⟫
  let V (α : κ × Bool) (l : Fin (m + 2)) : ℝ :=
    Y + endSign α.2 * ⟪u.1 l - z i Y (S + markTime t l), (P α).frame 1⟫
  have hsign (b : Bool) : endSign b * endSign b = 1 := by cases b <;> simp [endSign]
  have hsign' (b : Bool) (x : ℝ) : |endSign b * x| = |x| := by cases b <;> simp [endSign]
  have hVd (α : κ × Bool) (l) : endDistance width α.2 (V α l) = endDistance width α.2 Y +
      ⟪u.1 l - z i Y (S + markTime t l), (P α).frame 1⟫ := by
    rw [endDistance_add, ← mul_assoc, hsign, one_mul]
  have hterm (α : κ × Bool) (j : Fin (m + 2)) :
      (if StaysClose L width z T r₀ α i Y (S + markTime t j) then
        (P α).weight (u.1 j, u.1 (j + 1)) else 0) =
      if i = α.1 then periodizedIncrement ((h α).stripEnd hc).step L (a α j)
        (if j = Fin.last (m + 1) then a α 0 + L else a α (j + 1)) 0 *
          (P α).profile (endDistance width α.2 (V α j)) else 0 := by
    refine (h α).weight_eq_term hz hS hc hY hL ⟨(htc j).1.le, (htc j).2⟩ (fun l => ?_) ?_ ?_ ?_
    · rw [add_sub_cancel_left]
      exact (h4 α 0 l).le.trans he1
    · rw [add_sub_cancel_left, hsign']
      exact (h4 α 1 j).le.trans he1
    · intro hi hYe l k hk
      subst hi
      exact (h α).along_eq hz hY (by linarith) (hk.trans hρτ.le) _
    · intro hi hYe k hk
      subst hi
      rw [hVd]
      exact (h α).across_eq hz hY (by linarith) (by linarith) _
  have hsum : ∑ α, ∑ j, (if StaysClose L width z T r₀ α i Y (S + markTime t j) then
      (P α).weight (u.1 j, u.1 (j + 1)) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem (i, b) (Finset.mem_univ _) fun α _ hα => ?_]
    · rw [← sum_periodizedIncrement_cycle ((h (i, b)).stripEnd hc).step
        (by linarith [hS.short, hS.fine, hS.bound_pos] : 0 < L) (a (i, b))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm, if_pos rfl, (h (i, b)).profile.one, mul_one]
      rw [hVd]
      have h5 := abs_lt.mp (h4 (i, b) 1 j)
      exact abs_le.mpr ⟨by linarith [hd0 b, (h (i, b)).profile.inner_pos], by linarith [h5.2]⟩
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hterm]
      by_cases hi : i = α.1
      swap
      · exact if_neg hi
      have h5 : α = (i, !b) := by
        refine Prod.ext hi.symm ?_
        by_contra h6
        exact hα (Prod.ext hi.symm (by cases b <;> simp_all))
      subst h5
      rw [if_pos rfl, (h (i, !b)).profile.zero, mul_zero]
      rw [hVd]
      have h5 := abs_lt.mp (h4 (i, !b) 1 j)
      exact le_trans (by linarith [h5.1]) (le_abs_self _)
  rw [h3, hsum, sub_self, mul_zero, Pi.zero_apply]

end Remainder

/-- **The weight of the strip vanishes near the lines in the plateau of an end.** -/
theorem eventually_stripWeight_eq_zero (hL : 0 < L) (F : Bool → StripEnd width)
    (hF : ∀ b, (F b).top = b) {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point}
    {p : Point} (hG : IsGlide G E p L) {Y S : ℝ} (hY : Y ∈ Icc 0 width) (t : Fin (m + 1) → ℝ)
    {b : Bool} (hb : endDistance width b Y < (F b).inner)
    (hb' : (F (!b)).outer < endDistance width (!b) Y) :
    ∀ᶠ ζ' in 𝓝 (stripTuple E p S Y t), stripWeight F G E p L ζ'.1 = 0 := by
  have hac (b : Bool) (V : ℝ) : (F b).across V = endDistance width b V := by
    rw [StripEnd.across, hF, endDistance]
  have hd0 : 0 ≤ endDistance width b Y := by
    rw [endDistance_eq_abs hY]
    exact abs_nonneg _
  set e : ℝ := min ((F b).inner - endDistance width b Y)
    (endDistance width (!b) Y - (F (!b)).outer) with he
  have he0 : 0 < e := lt_min (sub_pos.mpr hb) (sub_pos.mpr hb')
  have he2 : e ≤ (F b).inner - endDistance width b Y := min_le_left _ _
  have he3 : e ≤ endDistance width (!b) Y - (F (!b)).outer := min_le_right _ _
  have hcoord (l : Fin (m + 1)) : ∀ᶠ ζ' : MarkedPoint m in 𝓝 (stripTuple E p S Y t),
      |⟪ζ'.1 l - p, E 1⟫ - Y| < e := by
    have hcont : Continuous fun ζ' : MarkedPoint m => |⟪ζ'.1 l - p, E 1⟫ - Y| := by
      fun_prop
    refine (hcont.tendsto (stripTuple E p S Y t)).eventually (gt_mem_nhds ?_)
    change |⟪stripPoint E p (S + markTime t l) Y - p, E 1⟫ - Y| < e
    rw [(stripPoint_coord E p _ Y).2, sub_self, abs_zero]
    exact he0
  filter_upwards [eventually_all.mpr hcoord] with ζ' h1
  have h2 (b : Bool) (l) : |endDistance width b ⟪ζ'.1 l - p, E 1⟫ - endDistance width b Y| < e := by
    rw [abs_endDistance_sub]
    exact h1 l
  have h3 := sum_stripEnds_eq_one hL F (fun l => ⟪ζ'.1 l - p, E 0⟫) (fun l => ⟪ζ'.1 l - p, E 1⟫) b
    (fun j => (F b).one _ (by
      rw [hac]
      have h4 := abs_lt.mp (h2 b j)
      exact abs_le.mpr ⟨by linarith [(F b).inner_pos], by linarith⟩))
    (fun j => (F (!b)).zero _ (by
      rw [hac]
      have h4 := abs_lt.mp (h2 (!b) j)
      exact le_trans (by linarith) (le_abs_self _)))
  rw [stripWeight]
  simp only [hG.along_closedMotions]
  rw [h3, sub_self]

end HearingTetrahedra.Wave.RowEvaluation
