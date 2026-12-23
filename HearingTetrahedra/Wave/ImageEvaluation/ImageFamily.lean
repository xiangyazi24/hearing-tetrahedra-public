import HearingTetrahedra.Wave.ImageEvaluation.ImageBandPath
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawFaces
import HearingTetrahedra.Wave.ImageEvaluation.LawContinuation
import HearingTetrahedra.Wave.ImageEvaluation.OrbitItinerary

/-!
# Displaced families of closed image rays

A closed ray that follows the image law, has reflection groups at all its points and starts in
the interior consists of folded straight pieces. It can therefore be displaced by every small
vector fixed by the composite of its contact motions.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {q : ℕ}

/-- A ray that is straight at a time and has reached a contact point after the elapsed time is
straight up to the contact. -/
theorem straight_to_contact {y : ℝ → Point} (hy : LipschitzWith 1 y) {a c : ℝ} (hac : a < c)
    (h : dist (y a) (y c) = c - a) {d : Point} (hd : StraightAt y a d) :
    a ≤ c ∧ y c = y a + (c - a) • d ∧ ∀ s ∈ Icc a c, y s = y a + (s - a) • d := by
  obtain ⟨ρ, hρ, hd⟩ := hd
  have hr : 0 < c - a := by linarith
  have hline := eq_lineMap_of_dist hy h
  set u := min (ρ / 2) (c - a) with hu
  have hu0 : 0 < u := lt_min (by positivity) hr
  have h1 := hd u (by
    rw [abs_of_pos hu0]
    exact (min_le_left _ _).trans_lt (by linarith))
  have h2 := hline (a + u) ⟨by linarith, by linarith [min_le_right (ρ / 2) (c - a)]⟩
  rw [h1, add_sub_cancel_left, AffineMap.lineMap_apply_module'] at h2
  have h3 : y c - y a = (c - a) • d := by
    have h4 : u • d = (u / (c - a)) • (y c - y a) := by
      rw [add_comm] at h2
      exact add_right_cancel h2
    have h5 := congrArg (fun z => ((c - a) / u) • z) h4
    simp only [smul_smul] at h5
    rw [show (c - a) / u * u = c - a by field_simp,
      show (c - a) / u * (u / (c - a)) = 1 by field_simp, one_smul] at h5
    exact h5.symm
  refine ⟨hac.le, by rw [← h3]; abel, fun s hs => ?_⟩
  rw [hline s hs, AffineMap.lineMap_apply_module', h3, smul_smul, div_mul_cancel₀ _ hr.ne',
    add_comm]

/-- **Folded pieces from data at the places.** Directions and contact motions that unfold each
piece between two places give folded pieces for the whole closed ray. -/
theorem unfolding_of_places (hv : AffineIndependent ℝ v) {y : Path} (hy : PeriodicRay v L y)
    (hchart : ∀ t, HasChart v (y t)) {a : Fin q → ℝ} {τ : ℕ → ℝ} (h : PlaceData v y L a τ)
    (c : Fin (q + 1) → ℝ) (hc : ∀ j : Fin (q + 1), c j ∈ Ioo (τ j) (τ (j + 1)))
    (hpass : ∀ j : Fin (q + 1), Passage v y (contactFaces v (y (c j))) (τ j) (τ (j + 1)) (c j))
    (d : Fin (q + 1) → Point) (hnorm : ∀ j, ‖d j‖ = 1)
    (hstraight : ∀ j : Fin (q + 1), StraightAt y (τ j) (d j))
    (M : Fin (q + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (hmotion : ∀ j, M j ∈ contactGroup v (contactFaces v (y (c j))))
    (hjoin : ∀ j : Fin (q + 1), M j (y (τ (j + 1))) = y (τ j) + (τ (j + 1) - τ j) • d j)
    (hturn : ∀ j : Fin (q + 1),
      (M j).linearIsometryEquiv (d (Fin.ofNat (q + 1) (j + 1))) = d j) :
    ∃ (T : ℕ → ℝ) (d' : ℕ → Point) (M' : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c' : ℕ → Point),
      Unfolding v y L (q + 1) T d' M' c' ∧ d' 0 = d 0 ∧ (∀ j : Fin (q + 1), M' j = M j) ∧
        (∀ i ≤ q + 1, T i = τ i) ∧ ∀ j : Fin (q + 1), d' j = d j ∧ c' j = y (c j) := by
  have hper := PeriodicRay.periodic hy
  have hτlt (i : ℕ) (hi : i < q + 1) : τ i < τ (i + 1) := h.lt hi
  -- the periodic data
  let r (i : ℕ) : Fin (q + 1) := Fin.ofNat (q + 1) i
  let T (i : ℕ) : ℝ := τ (i % (q + 1)) + (i / (q + 1) : ℕ) * L
  have hr (i : ℕ) : (r i : ℕ) = i % (q + 1) := rfl
  have hTper (i : ℕ) : T (i + (q + 1)) = T i + L := by
    simp only [T, Nat.add_mod_right, Nat.add_div_right i (Nat.succ_pos q)]
    push_cast
    ring
  have hpath (i : ℕ) (s : ℝ) : y (s + (i / (q + 1) : ℕ) * L) = y s := by
    rw [← nsmul_eq_mul]
    exact hper.nsmul _ s
  have hTlt (i : ℕ) (hi : i < q + 1) : T i = τ i := by
    simp [T, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  have hTsucc (i : ℕ) : T (i + 1) = τ (i % (q + 1) + 1) + (i / (q + 1) : ℕ) * L := by
    have h1 : i + 1 = (i % (q + 1) + 1) + (q + 1) * (i / (q + 1)) := by
      have := Nat.mod_add_div i (q + 1)
      omega
    have h2 (m k : ℕ) : T (m + (q + 1) * k) = T m + k * L := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← add_assoc, hTper, ih]
        push_cast
        ring
    have h3 : T (i % (q + 1) + 1) = τ (i % (q + 1) + 1) := by
      rcases (Nat.succ_le_of_lt (Nat.mod_lt i (Nat.succ_pos q))).lt_or_eq with hlt | heq
      · exact hTlt _ hlt
      · change i % (q + 1) + 1 = q + 1 at heq
        have h4 := hTper 0
        rw [zero_add, hTlt 0 (Nat.succ_pos q), h.zero, zero_add] at h4
        rw [heq, h4, h.last]
    conv_lhs => rw [h1]
    rw [h2, h3]
  have hyT (i : ℕ) : y (T i) = y (τ (r i)) := by
    rw [hr]
    exact hpath i _
  have hyT' (i : ℕ) : y (T (i + 1)) = y (τ (r i + 1)) := by
    rw [hr, hTsucc]
    exact hpath i _
  have hlen (i : ℕ) : T (i + 1) - T i = τ (r i + 1) - τ (r i) := by
    rw [hr, hTsucc]
    simp only [T]
    ring
  have hrper (i : ℕ) : r (i + (q + 1)) = r i := by
    ext
    rw [hr, hr, Nat.add_mod_right]
  have hrsucc (i : ℕ) : r (i + 1) = Fin.ofNat (q + 1) ((r i : ℕ) + 1) := by
    ext
    change (i + 1) % (q + 1) = (i % (q + 1) + 1) % (q + 1)
    rw [Nat.mod_add_mod]
  have hinside (j : Fin (q + 1)) : ∀ k, 0 < bary v k (y (τ j)) := h.inside j j.isLt
  -- the pieces
  have hpiece (j : Fin (q + 1)) : ∀ s ∈ Icc (τ j) (τ (j + 1)),
      y s = fold v (y (c j)) (y (τ j) + (s - τ j) • d j) ∧
        ∀ k, k ∉ contactFaces v (y (c j)) → 0 < bary v k (y s) := by
    intro s hs
    have hj := j.isLt
    have hp := hpass j
    have hball : y s ∈ Metric.closedBall (y (τ j)) (τ (j + 1) - τ j) := by
      have h1 := (lipschitz_of_periodicRay hy).dist_le_mul s (τ j)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])] at h1
      exact Metric.mem_closedBall.mpr (h1.trans (by linarith [hs.2]))
    refine ⟨?_, fun k hk => hp.room hball k hk⟩
    obtain ⟨Ic, U, e, hch⟩ := hchart (c j)
    have hcen : ∀ k, 0 ≤ bary v k (y (c j)) := fun k => PeriodicRay.inside hy _ k
    have hcone (t : ℝ) : y t ∈ closedCone v (y (c j)) :=
      fun k _ => PeriodicRay.inside hy t k
    have hlip := lipschitz_of_periodicRay hy
    have hmid := hc j
    obtain ⟨h1, h2, h3⟩ := straight_to_contact hlip hmid.1 hp.before (hstraight j)
    rcases le_total s (c j) with hsc | hsc
    · have h4 := h3 s ⟨hs.1, hsc⟩
      rw [← h4]
      exact (fold_eq hv hch hcen (M := 1) (one_mem _) (hcone s)).symm
    · have hMc : M j (y (c j)) = y (c j) := motion_fixes hch (hmotion j)
      have hMlip : LipschitzWith 1 (fun t => M j (y t)) :=
        LipschitzWith.of_dist_le_mul fun s t => by
          rw [(M j).dist_map]
          exact hlip.dist_le_mul s t
      have hend : M j (y (τ (j + 1))) =
          y (τ j) + (τ (j + 1) - τ j) • d j := hjoin j
      have hd : dist (M j (y (c j))) (M j (y (τ (j + 1)))) = τ (j + 1) - c j := by
        rw [(M j).dist_map]
        exact hp.after
      have h4 := eq_lineMap_of_dist (g := fun t => M j (y t)) hMlip hd s ⟨hsc, hs.2⟩
      have h5 : M j (y s) = y (τ j) + (s - τ j) • d j := by
        have h6 : τ (j + 1) - c j ≠ 0 := by
          have := hmid.2
          linarith
        rw [h4, AffineMap.lineMap_apply_module, hMc, hend, h2]
        match_scalars
        · field_simp
          ring
        · field_simp
          ring
      have h7 : (M j)⁻¹ (M j (y s)) = y s := by
        change ((M j)⁻¹ * M j) (y s) = y s
        rw [inv_mul_cancel]
        rfl
      rw [← h5]
      exact ((fold_eq hv hch hcen (inv_mem (hmotion j)) (h7.symm ▸ hcone s)).trans h7).symm

  have hTle : ∀ i ≤ q + 1, T i = τ i := fun i hi => by
    rcases hi.lt_or_eq with hlt | heq
    · exact hTlt i hlt
    · have h4 := hTper 0
      rw [zero_add, hTlt 0 (Nat.succ_pos q), h.zero, zero_add] at h4
      rw [heq, h4, h.last]
  have hrj (j : Fin (q + 1)) : r j = j := by
    ext
    rw [hr, Nat.mod_eq_of_lt j.isLt]
  refine ⟨T, fun i => d (r i), fun i => M (r i), fun i => y (c (r i)), ?_, ?_, fun j => ?_,
    hTle, fun j => ⟨congrArg d (hrj j), congrArg (fun k => y (c k)) (hrj j)⟩⟩
  swap
  · change d (r 0) = d 0
    rfl
  swap
  · change M (r j) = M j
    rw [hrj]
  refine
    { count := Nat.succ_pos q
      zero := by rw [hTlt 0 (Nat.succ_pos q), h.zero]
      mono := fun i => by
        have h1 := hlen i
        have h2 := hτlt (r i) (r i).isLt
        linarith
      time_period := hTper
      dir_period := fun i => by simp only [hrper]
      motion_period := fun i => by simp only [hrper]
      center_period := fun i => by simp only [hrper]
      chart := fun i => hchart _
      center := fun i k => PeriodicRay.inside hy _ k
      motion := fun i => hmotion (r i)
      norm := fun i => hnorm _
      turn := fun i => by
        have h1 := hturn (r i)
        rwa [← hrsucc] at h1
      join := fun i => by
        rw [hyT', hyT, hlen]
        exact hjoin (r i)
      inside := fun i => by
        rw [hyT]
        exact hinside (r i)
      piece := fun i s hs => by
        have h1 : s - (i / (q + 1) : ℕ) * L ∈ Icc (τ (r i)) (τ (r i + 1)) := by
          have h2 := hs.2
          rw [hTsucc] at h2
          have h3 := hs.1
          simp only [T] at h3
          rw [hr]
          exact ⟨by linarith, by linarith⟩
        have h4 := hpiece (r i) _ h1
        have h5 := hpath i (s - (i / (q + 1) : ℕ) * L)
        rw [sub_add_cancel] at h5
        rw [h5, hyT]
        have h6 : s - T i = s - (i / (q + 1) : ℕ) * L - τ (r i) := by
          simp only [T, hr]
          ring
        rw [h6]
        exact h4
      periodic := hper }

/-- **Folded pieces from an adapted itinerary, with the contacts.** The pieces are the gaps of
positive duration, and each passes its chart point on a straight segment. -/
theorem exists_unfolding_of_itinerary_contacts (hv : AffineIndependent ℝ v)
    {O : DirectedOrbit v L} {a : Fin q → ℝ} {τ : ℕ → ℝ} (h : PlaceData v O.path L a τ)
    (hlaw : FollowsImageLaw v O.path) (hchart : ∀ t, HasChart v (O.path t))
    (I : ImageItinerary O a) (hI : I.Adapted) :
    ∃ (T : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
      Unfolding v O.path L (q + 1) T d M c ∧ d 0 = O.dir ∧
        (∀ j : Fin (q + 1), M j = I.motion j.succ) ∧
        (∀ j : Fin (q + 1), d j = I.dir j.succ) ∧
        ∀ j : Fin (q + 1), ∃ s ∈ Ioo (T j) (T (j + 1)),
          c j = O.path s ∧ O.path s = O.path (T j) + (s - T j) • d j := by
  have hy : PeriodicRay v L O.path := O.mem
  have hper := PeriodicRay.periodic hy
  have hstep := fun i (hi : i < q + 1) => h.step i hi
  choose! c hc hpass using hstep
  have hsucc (j : Fin (q + 1)) : placeTime L a j.succ = τ j := h.placeTime_succ j
  have hτlt (i : ℕ) (hi : i < q + 1) : τ i < τ (i + 1) := h.lt hi
  -- the durations and the ends of the gaps
  have hdur (j : Fin (q + 1)) : gapDuration L a j.succ = τ (j + 1) - τ j := by
    refine Fin.cases ?_ (fun l => ?_) j
    · change L - 0 - ∑ l, a l = τ 1 - τ 0
      rw [h.sum_eq, h.zero]
      ring
    · change gapDuration L a l.succ.succ = τ (l + 1 + 1) - τ (l + 1)
      have h1 : gapDuration L a l.succ.succ = a l := delayPoint_later a (0, L) l
      rw [h1, h.duration]
  have hnext (j : Fin (q + 1)) :
      O.path (placeTime L a (j.succ + 1)) = O.path (τ (j + 1)) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.succ_last, Fin.last_add_one, Fin.val_last, h.last]
      have h1 : O.path L = O.path 0 := by simpa using hper 0
      rw [h1]
      rfl
    · have h1 : i.castSucc.succ + 1 = i.succ.succ := by
        rw [Fin.succ_castSucc, Fin.coeSucc_eq_succ]
      rw [h1, hsucc]
      rfl
  have hdirnext (j : Fin (q + 1)) :
      I.dir (j.succ + 1) = I.dir (Fin.ofNat (q + 1) (j + 1)).succ := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h1 : Fin.ofNat (q + 1) ((Fin.last q : ℕ) + 1) = 0 := by
        ext
        simp
      rw [h1, Fin.succ_last, Fin.last_add_one, I.dir_zero]
      exact I.dir_one.symm
    · have h1 : Fin.ofNat (q + 1) ((i.castSucc : ℕ) + 1) = i.succ := by
        ext
        simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
      rw [h1, Fin.succ_castSucc, Fin.coeSucc_eq_succ]
  -- the motion of a gap belongs to the group of its contact point
  have hmotion (j : Fin (q + 1)) :
      I.motion j.succ ∈ contactGroup v (contactFaces v (O.path (c j))) := by
    have hj := j.isLt
    have hp := hpass j hj
    have hoff : ∀ s ∈ Icc (τ j) (τ (j + 1)),
        O.path s ∈ offFaces v (contactFaces v (O.path (c j))) := fun s hs => by
      refine hp.room ?_
      have h1 := (lipschitz_of_periodicRay hy).dist_le_mul s (τ j)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])] at h1
      exact Metric.mem_closedBall.mpr (h1.trans (by linarith [hs.2]))
    obtain ⟨N, hN, hdist⟩ := exists_motion_of_followsImageLaw hy hlaw (hτlt j hj).le hoff
    obtain ⟨J, hreg, hgroup⟩ := hI j.succ
    have hsub : contactFaces v (O.path (c j)) ⊆ J := by
      intro k hk
      by_contra hkJ
      have h1 : O.path (c j) ∈ I.region j.succ := by
        refine I.reach j.succ ?_
        have h2 := (lipschitz_of_periodicRay hy).dist_le_mul (c j) (τ j)
        rw [NNReal.coe_one, one_mul, Real.dist_eq,
          abs_of_nonneg (by linarith [(hc j hj).1])] at h2
        rw [hsucc, hdur]
        exact Metric.mem_closedBall.mpr (h2.trans (by linarith [(hc j hj).2]))
      rw [hreg] at h1
      exact (h1 k hkJ).ne' (hp.contact k hk)
    obtain ⟨γ, hγ⟩ := (hgroup N).mp (contactGroup_mono v hsub hN)
    have h1 : γ = I.element j.succ := by
      refine I.unique j.succ γ ?_
      rw [hγ, hnext, hsucc, hdur]
      exact hdist
    change imageMotion (I.group j.succ) (I.place j.succ) (I.element j.succ) ∈ _
    rwa [← h1, hγ]
  have hjoin (j : Fin (q + 1)) : I.motion j.succ (O.path (τ (j + 1))) =
      O.path (τ j) + (τ (j + 1) - τ j) • I.dir j.succ := by
    have h1 := I.unfold j.succ
    rwa [hnext, hsucc, hdur] at h1
  have hturn (j : Fin (q + 1)) : (I.motion j.succ).linearIsometryEquiv
      (I.dir (Fin.ofNat (q + 1) (j + 1)).succ) = I.dir j.succ := by
    rw [← hdirnext]
    exact I.turn j.succ
  have hstr (j : Fin (q + 1)) : StraightAt O.path (τ j) (I.dir j.succ) :=
    ⟨I.radius, I.radius_pos, fun u hu => by rw [← hsucc]; exact I.straight j.succ u hu⟩
  obtain ⟨T, d', M', c', hU, hd, hM, hT, hdc⟩ := unfolding_of_places hv hy hchart h (fun j => c j)
    (fun j => hc j j.isLt) (fun j => hpass j j.isLt) (fun j => I.dir j.succ)
    (fun j => I.norm_dir _) hstr (fun j => I.motion j.succ) hmotion hjoin hturn
  refine ⟨T, d', M', c', hU, hd.trans I.dir_one, hM, fun j => (hdc j).1, fun j => ?_⟩
  have h1 : T j = τ j := hT j j.isLt.le
  have h2 : T (j + 1) = τ (j + 1) := hT (j + 1) j.isLt
  refine ⟨c j, ?_, (hdc j).2, ?_⟩
  · rw [h1, h2]
    exact hc j j.isLt
  · rw [h1, (hdc j).1]
    exact (straight_to_contact (lipschitz_of_periodicRay hy) (hc j j.isLt).1
      (hpass j j.isLt).before (hstr j)).2.1

/-- **Places and contact motions of a closed image ray.** A closed ray that follows the image
law, has reflection groups at all its points and starts in the interior passes finitely many
contact points between interior places, and every choice of contact motions that keeps the length
of each piece unfolds it into folded straight pieces. -/
theorem exists_places_unfolding (hv : AffineIndependent ℝ v) (hL : 0 < L) {y : Path}
    (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (hchart : ∀ t, HasChart v (y t))
    (hin : ∀ k, 0 < bary v k (y 0)) :
    ∃ (q : ℕ) (τ : ℕ → ℝ) (x : Fin (q + 1) → Point),
      (∀ j : Fin (q + 1), τ j < τ (j + 1)) ∧ (∀ j, HasChart v (x j)) ∧
      (∀ j k, 0 ≤ bary v k (x j)) ∧
      (∀ j : Fin (q + 1), ∀ s ∈ Icc (τ j) (τ (j + 1)),
        y s ∈ offFaces v (contactFaces v (x j))) ∧
      ∀ N : Fin (q + 1) → Point ≃ᵃⁱ[ℝ] Point,
        (∀ j : Fin (q + 1), N j ∈ contactGroup v (contactFaces v (x j)) ∧
          dist (y (τ j)) (N j (y (τ (j + 1)))) = τ (j + 1) - τ j) →
        ∃ (T : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
          Unfolding v y L (q + 1) T d M c ∧ StraightAt y 0 (d 0) ∧
            (∀ j : Fin (q + 1), M j = N j) ∧ (∀ i ≤ q + 1, T i = τ i) ∧
            ∀ j : Fin (q + 1), ∃ s ∈ Ioo (τ j) (τ (j + 1)),
              c j = y s ∧ y s = y (τ j) + (s - τ j) • d j := by
  have hper := PeriodicRay.periodic hy
  have htr : Transversal v y := transversal_of_exists_interior hv hL hy hchart hlaw hin
  obtain ⟨q, a, τ, h⟩ := exists_placeData hy htr hL hin
  have hstep := fun j : Fin (q + 1) => h.step j j.isLt
  choose c hc hpass using hstep
  have hst : ∀ j : Fin (q + 1), ∃ d : Point, ‖d‖ = 1 ∧ StraightAt y (τ j) d := fun j => by
    obtain ⟨ρ, d, hρ, hd, hs⟩ := exists_straight hy (h.inside j j.isLt)
    exact ⟨d, hd, ρ, hρ, hs⟩
  choose d hnorm hstraight using hst
  have hnext (j : Fin (q + 1)) :
      StraightAt y (τ (j + 1)) (d (Fin.ofNat (q + 1) (j + 1))) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h1 : Fin.ofNat (q + 1) ((Fin.last q : ℕ) + 1) = 0 := by
        ext
        simp
      obtain ⟨ρ, hρ, hs⟩ := hstraight 0
      rw [h1, Fin.val_last, h.last]
      refine ⟨ρ, hρ, fun u hu => ?_⟩
      have h2 := hs u hu
      rw [Fin.val_zero, h.zero, zero_add] at h2
      have h3 : y L = y 0 := by simpa using hper 0
      rw [add_comm, hper, h3, h2]
    · have h1 : Fin.ofNat (q + 1) ((i.castSucc : ℕ) + 1) = i.succ := by
        ext
        simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
      rw [h1]
      exact hstraight i.succ
  have hlip := lipschitz_of_periodicRay hy
  have hoff (j : Fin (q + 1)) : ∀ s ∈ Icc (τ j) (τ (j + 1)),
      y s ∈ offFaces v (contactFaces v (y (c j))) := fun s hs => by
    refine (hpass j).room ?_
    have h1 := hlip.dist_le_mul s (τ j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])] at h1
    exact Metric.mem_closedBall.mpr (h1.trans (by linarith [hs.2]))
  refine ⟨q, τ, fun j => y (c j), fun j => h.lt j.isLt, fun j => hchart _,
    fun j k => PeriodicRay.inside hy _ k, hoff, fun N hN => ?_⟩
  have hm : ∀ j : Fin (q + 1),
      N j (y (τ (j + 1))) = y (τ j) + (τ (j + 1) - τ j) • d j ∧
        (N j).linearIsometryEquiv (d (Fin.ofNat (q + 1) (j + 1))) = d j := fun j => by
    obtain ⟨I, U, e, hch⟩ := hchart (c j)
    exact image_law hlip (hc j).1 (hc j).2 (hpass j).before (hpass j).after (hstraight j)
      (hnext j) (N j) (motion_fixes hch (hN j).1) (hN j).2
  obtain ⟨T, d', M', c', hU, hd, hM, hT, hdc⟩ := unfolding_of_places hv hy hchart h c hc hpass d hnorm
    hstraight N (fun j => (hN j).1) (fun j => (hm j).1) (fun j => (hm j).2)
  have hcontact (j : Fin (q + 1)) : ∃ s ∈ Ioo (τ j) (τ (j + 1)),
      c' j = y s ∧ y s = y (τ j) + (s - τ j) • d' j := by
    refine ⟨c j, hc j, (hdc j).2, ?_⟩
    rw [(hdc j).1]
    exact (straight_to_contact hlip (hc j).1 (hpass j).before (hstraight j)).2.1
  refine ⟨T, d', M', c', hU, ?_, hM, hT, hcontact⟩
  obtain ⟨ρ, hρ, hs⟩ := hstraight 0
  refine ⟨ρ, hρ, fun u hu => ?_⟩
  have h1 := hs u hu
  rw [Fin.val_zero, h.zero] at h1
  rw [hd]
  exact h1

/-- **Folded pieces of a closed image ray.** A closed ray that follows the image law, has
reflection groups at all its points and starts in the interior consists of folded straight
pieces, the first of which starts in the direction of the ray. -/
theorem exists_unfolding (hv : AffineIndependent ℝ v) (hL : 0 < L) {y : Path}
    (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (hchart : ∀ t, HasChart v (y t))
    (hin : ∀ k, 0 < bary v k (y 0)) :
    ∃ (n : ℕ) (T : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
      Unfolding v y L n T d M c ∧ StraightAt y 0 (d 0) := by
  obtain ⟨q, τ, x, hτ, -, -, hoff, hU⟩ := exists_places_unfolding hv hL hy hlaw hchart hin
  have hm := fun j : Fin (q + 1) =>
    exists_motion_of_followsImageLaw hy hlaw (hτ j).le (hoff j)
  choose N hN hdist using hm
  obtain ⟨T, d, M, c, h1, h2, -⟩ := hU N fun j => ⟨hN j, hdist j⟩
  exact ⟨q + 1, T, d, M, c, h1, h2⟩

end HearingTetrahedra.Wave.ImageEvaluation
