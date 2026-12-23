import HearingTetrahedra.Wave.ImageEvaluation.ImageBandPath
import HearingTetrahedra.Wave.ImageEvaluation.ImageBoundaryTurns
import HearingTetrahedra.Wave.ImageEvaluation.FreeChain

/-!
# Folding an unfolded tuple to a closed ray

If a choice of image motions unfolds a tuple to a straight closed line, and the gaps of the tuple
stay in balls in which the tetrahedron is a reflection cone, then the folded line is a periodic
ray of the tetrahedron.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point}

/-- A ball about a point with a reflection group, away from the faces that do not contain the
centre. -/
structure ChartBall (v : Fin 4 → Point) (q : Point) (R : ℝ) : Prop where
  /-- The centre has a reflection group. -/
  chart : HasChart v q
  /-- The centre lies in the tetrahedron. -/
  inside : ∀ k, 0 ≤ bary v k q
  /-- The other faces stay away. -/
  clear : ∀ k ∉ contactFaces v q, ∀ x ∈ Metric.ball q R, 0 < bary v k x

/-- The motions of the group fix the centre. -/
theorem ChartBall.fixes {q : Point} {R : ℝ} (h : ChartBall v q R) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v q)) : M q = q := by
  obtain ⟨I, U, e, hc⟩ := h.chart
  exact motion_fixes hc hM

/-- The motions of the group preserve the ball. -/
theorem ChartBall.motion_mem {q : Point} {R r : ℝ} (h : ChartBall v q R)
    {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ contactGroup v (contactFaces v q)) {x : Point}
    (hx : x ∈ Metric.ball q r) : M x ∈ Metric.ball q r := by
  have h1 := M.dist_map x q
  rw [h.fixes hM] at h1
  rwa [Metric.mem_ball, h1]

/-- The folded point is an image in the closed cone. -/
theorem ChartBall.fold_spec (hv : AffineIndependent ℝ v) {q : Point} {R : ℝ}
    (h : ChartBall v q R) (x : Point) :
    (∃ M ∈ contactGroup v (contactFaces v q), M x = fold v q x) ∧ fold v q x ∈ closedCone v q := by
  obtain ⟨I, U, e, hc⟩ := h.chart
  exact ImageEvaluation.fold_spec hv hc x

/-- An image in the closed cone is the folded point. -/
theorem ChartBall.fold_eq (hv : AffineIndependent ℝ v) {q : Point} {R : ℝ}
    (h : ChartBall v q R) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v q)) {x : Point} (hx : M x ∈ closedCone v q) :
    fold v q x = M x := by
  obtain ⟨I, U, e, hc⟩ := h.chart
  exact ImageEvaluation.fold_eq hv hc h.inside hM hx

/-- The folding map is constant on orbits. -/
theorem ChartBall.fold_motion (hv : AffineIndependent ℝ v) {q : Point} {R : ℝ}
    (h : ChartBall v q R) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v q)) (x : Point) :
    fold v q (M x) = fold v q x := by
  obtain ⟨I, U, e, hc⟩ := h.chart
  exact ImageEvaluation.fold_motion hv hc h.inside hM x

/-- Folding keeps the points of the ball in the ball. -/
theorem ChartBall.fold_mem (hv : AffineIndependent ℝ v) {q : Point} {R r : ℝ}
    (h : ChartBall v q R) {x : Point} (hx : x ∈ Metric.ball q r) :
    fold v q x ∈ Metric.ball q r := by
  obtain ⟨⟨M, hM, hMx⟩, _⟩ := h.fold_spec hv x
  rw [← hMx]
  exact h.motion_mem hM hx

/-- A point of the ball folds into the tetrahedron. -/
theorem ChartBall.fold_inside (hv : AffineIndependent ℝ v) {q : Point} {R : ℝ}
    (h : ChartBall v q R) {x : Point} (hx : x ∈ Metric.ball q R) (k : Fin 4) :
    0 ≤ bary v k (fold v q x) := by
  by_cases hk : k ∈ contactFaces v q
  · exact (h.fold_spec hv x).2 k hk
  · exact (h.clear k hk _ (h.fold_mem hv hx)).le

/-- A ball inside another ball has fewer faces through its centre. -/
theorem ChartBall.faces_subset {p q : Point} {r R : ℝ} (hr : 0 < r) (hq : ChartBall v q R)
    (hsub : Metric.ball p r ⊆ Metric.ball q R) : contactFaces v p ⊆ contactFaces v q := by
  intro k hk
  by_contra hne
  exact (hq.clear k hne p (hsub (Metric.mem_ball_self hr))).ne' (mem_contactFaces.mp hk)

/-- The folding maps of a ball and of a ball inside it agree on the smaller ball. -/
theorem ChartBall.fold_eq_fold (hv : AffineIndependent ℝ v) {p q : Point} {r R : ℝ} (hr : 0 < r)
    (hp : ChartBall v p r) (hq : ChartBall v q R) (hsub : Metric.ball p r ⊆ Metric.ball q R)
    {x : Point} (hx : x ∈ Metric.ball p r) : fold v q x = fold v p x := by
  obtain ⟨⟨M, hM, hMx⟩, hcone⟩ := hp.fold_spec hv x
  rw [← hMx] at hcone ⊢
  refine hq.fold_eq hv (contactGroup_mono v (hq.faces_subset hr hsub) hM) fun k _ => ?_
  by_cases hk : k ∈ contactFaces v p
  · exact hcone k hk
  · exact (hp.clear k hk _ (hp.motion_mem hM hx)).le

/-- Every nonnegative time lies in one of the consecutive intervals of a sequence of times. -/
private theorem exists_interval {T : ℕ → ℝ} (h0 : T 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    (hex : ∃ n, s < T n) : ∃ n, T n ≤ s ∧ s < T (n + 1) := by
  classical
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h => by
    rw [h, h0] at h1
    exact absurd h1 (not_lt.mpr hs)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h2
  refine ⟨n, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rwa [hn] at h1

/-- **Gluing.** Pieces on consecutive intervals that agree at the common ends and repeat after `n`
intervals define a periodic function. -/
theorem exists_periodic_glue {n : ℕ} {T : ℕ → ℝ} (h0 : T 0 = 0) (hmono : StrictMono T)
    {L : ℝ} (hL : 0 < L) (hper : ∀ i, T (i + n) = T i + L) {P : ℕ → ℝ → Point}
    (hP : ∀ i s, P (i + n) (s + L) = P i s)
    (hjoin : ∀ i, P i (T (i + 1)) = P (i + 1) (T (i + 1))) :
    ∃ y : ℝ → Point, Function.Periodic y L ∧
      ∀ i, ∀ s ∈ Icc (T i) (T (i + 1)), y s = P i s := by
  classical
  have hbig (k : ℕ) : T (k * n) = k * L := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.succ_mul, hper, ih]
      push_cast
      ring
  have hex (s : ℝ) : ∃ i, s < T i := by
    obtain ⟨k, hk⟩ := exists_nat_gt (s / L)
    refine ⟨k * n, ?_⟩
    rw [hbig]
    exact (div_lt_iff₀ hL).mp hk
  have hT0 (i : ℕ) : 0 ≤ T i := h0 ▸ hmono.monotone (Nat.zero_le i)
  have hidx (s : ℝ) : ∃ i, 0 ≤ s → T i ≤ s ∧ s < T (i + 1) := by
    by_cases hs : 0 ≤ s
    · obtain ⟨i, hi⟩ := exists_interval h0 hs (hex s)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose idx hidx using hidx
  let Y : ℝ → Point := fun s => P (idx s) s
  have huniq {i j : ℕ} {s : ℝ} (hi : T i ≤ s ∧ s < T (i + 1)) (hj : T j ≤ s ∧ s < T (j + 1)) :
      i = j := by
    have h1 := hmono.lt_iff_lt.mp (hi.1.trans_lt hj.2)
    have h2 := hmono.lt_iff_lt.mp (hj.1.trans_lt hi.2)
    omega
  have hY (i : ℕ) (s : ℝ) (hs : s ∈ Icc (T i) (T (i + 1))) : Y s = P i s := by
    have hs0 : 0 ≤ s := (hT0 i).trans hs.1
    rcases hs.2.lt_or_eq with h1 | h1
    · simp only [Y, huniq (hidx s hs0) ⟨hs.1, h1⟩]
    · have h2 : idx s = i + 1 := huniq (hidx s hs0) ⟨h1.ge, h1 ▸ hmono (Nat.lt_succ_self _)⟩
      simp only [Y, h2]
      rw [h1, hjoin]
  have hYL (s : ℝ) (hs : 0 ≤ s) : Y (s + L) = Y s := by
    obtain ⟨h1, h2⟩ := hidx s hs
    have h3 := hY (idx s + n) (s + L) ⟨by rw [hper]; linarith, by
      rw [show idx s + n + 1 = (idx s + 1) + n by ring, hper]
      linarith⟩
    rw [h3, hP]
  have hYk (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : Y (s + k * L) = Y s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show s + ((k + 1 : ℕ) : ℝ) * L = (s + k * L) + L by push_cast; ring,
        hYL _ (by positivity), ih]
  refine ⟨fun s => Y (toIcoMod hL 0 s), fun s => ?_, fun i s hs => ?_⟩
  · beta_reduce
    rw [toIcoMod_add_right]
  · have hs0 : 0 ≤ s := (hT0 i).trans hs.1
    beta_reduce
    rw [← hY i s hs]
    have h1 := toIcoMod_mem_Ico hL 0 s
    have h2 : 0 ≤ toIcoDiv hL 0 s := by
      by_contra hneg
      have h3 : ((toIcoDiv hL 0 s : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast (by omega : toIcoDiv hL 0 s ≤ -1)
      have h4 := toIcoMod_add_toIcoDiv_zsmul hL 0 s
      rw [zsmul_eq_mul] at h4
      have h5 := h1.2
      nlinarith
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h2
    have h4 := toIcoMod_add_toIcoDiv_zsmul hL 0 s
    rw [hk, zsmul_eq_mul, Int.cast_natCast] at h4
    conv_rhs => rw [← h4]
    exact (hYk k _ h1.1).symm

variable {m : ℕ}

/-- **Folding.** A tuple that is unfolded by motions of the groups of its gaps to a straight closed
line folds to a periodic ray. In every gap the ray is the folded segment. -/
theorem exists_ray_of_unfoldsAlong (hv : AffineIndependent ℝ v) {p q : Fin (m + 1) → Point}
    {r R : Fin (m + 1) → ℝ} (hr : ∀ j, 0 < r j) (hp : ∀ j, ChartBall v (p j) (r j))
    (hq : ∀ j, ChartBall v (q j) (R j))
    (here : ∀ j, Metric.ball (p j) (r j) ⊆ Metric.ball (q j) (R j))
    (next : ∀ j, Metric.ball (p (j + 1)) (r (j + 1)) ⊆ Metric.ball (q j) (R j))
    {N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hN : ∀ j, N j ∈ contactGroup v (contactFaces v (q j))) {z : MarkedPoint m}
    (hz : ∀ j, z.1 j ∈ Metric.ball (p j) (r j)) (ht : ∀ j, 0 < z.2 j) {ν : Fin (m + 1) → Point}
    (hroom : ∀ j, ∀ s ∈ Icc 0 (z.2 j), z.1 j + s • ν j ∈ Metric.ball (q j) (R j))
    (hu : UnfoldsAlong N ν z) :
    ∃ y : Path, PeriodicRay v (∑ j, z.2 j) y ∧
      ∀ j, ∀ s ∈ Icc 0 (z.2 j), y (markTime z.2 j + s) = fold v (q j) (z.1 j + s • ν j) := by
  let J : ℕ → Fin (m + 1) := fun n => Fin.ofNat (m + 1) n
  let T : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, z.2 (J i)
  let L : ℝ := ∑ j, z.2 j
  have hJ1 (n : ℕ) : J (n + 1) = J n + 1 := by
    apply Fin.ext
    simp [J, Fin.val_add]
  have hJn (n : ℕ) : J (n + (m + 1)) = J n := by
    apply Fin.ext
    simp [J]
  have hJv (j : Fin (m + 1)) : J j = j := by
    apply Fin.ext
    simp [J]
  have hT1 (n : ℕ) : T (n + 1) = T n + z.2 (J n) := Finset.sum_range_succ _ _
  have hmono : StrictMono T := strictMono_nat_of_lt_succ fun n => by
    rw [hT1]
    linarith [ht (J n)]
  have hTL : T (m + 1) = L := by
    simp only [T, L]
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [hJv]
  have hper (n : ℕ) : T (n + (m + 1)) = T n + L := by
    induction n with
    | zero => rw [zero_add, hTL]; simp [T]
    | succ n ih =>
      rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by ring, hT1, ih, hJn, hT1]
      ring
  have hL : 0 < L := Finset.sum_pos (fun j _ => ht j) Finset.univ_nonempty
  have hTv (j : Fin (m + 1)) : T j = markTime z.2 j := by
    simp only [T, markTime]
    refine Finset.sum_nbij (fun i => J i) (fun i hi => ?_) (fun i hi i' hi' h => ?_)
      (fun i hi => ?_) fun i _ => rfl
    · rw [Finset.mem_Iio, Fin.lt_def]
      have h1 := Finset.mem_range.mp hi
      simpa [J, Nat.mod_eq_of_lt (h1.trans j.isLt)] using h1
    · have h1 := Finset.mem_range.mp hi
      have h2 := Finset.mem_range.mp hi'
      have h3 := congrArg Fin.val h
      simpa [J, Nat.mod_eq_of_lt (h1.trans j.isLt), Nat.mod_eq_of_lt (h2.trans j.isLt)] using h3
    · have h1 := Finset.mem_Iio.mp hi
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr h1), hJv i⟩
  let P : ℕ → ℝ → Point := fun n s => fold v (q (J n)) (z.1 (J n) + (s - T n) • ν (J n))
  have hturn (j : Fin (m + 1)) (σ : ℝ) :
      z.1 j + (z.2 j + σ) • ν j = N j (z.1 (j + 1) + σ • ν (j + 1)) := by
    obtain ⟨_, h2, h3⟩ := hu j
    have h4 : N j (z.1 (j + 1)) = z.1 j + z.2 j • ν j := by
      rw [← h2, gapVector]
      abel
    rw [motion_add, map_smul, h3, h4, add_smul, add_assoc]
  -- the end of a piece in the group of the next mark
  have hleft (j : Fin (m + 1)) (σ : ℝ)
      (hσ : z.1 (j + 1) + σ • ν (j + 1) ∈ Metric.ball (p (j + 1)) (r (j + 1))) :
      fold v (q j) (z.1 j + (z.2 j + σ) • ν j) =
        fold v (p (j + 1)) (z.1 (j + 1) + σ • ν (j + 1)) := by
    rw [hturn, (hq j).fold_motion hv (hN j)]
    exact ChartBall.fold_eq_fold hv (hr _) (hp _) (hq j) (next j) hσ
  have hright (j : Fin (m + 1)) (σ : ℝ) (hσ : z.1 j + σ • ν j ∈ Metric.ball (p j) (r j)) :
      fold v (q j) (z.1 j + σ • ν j) = fold v (p j) (z.1 j + σ • ν j) :=
    ChartBall.fold_eq_fold hv (hr _) (hp _) (hq j) (here j) hσ
  have hjoin (n : ℕ) : P n (T (n + 1)) = P (n + 1) (T (n + 1)) := by
    have h1 := hleft (J n) 0 (by simpa using hz _)
    have h2 := hright (J n + 1) 0 (by simpa using hz _)
    simp only [P, hT1, add_sub_cancel_left, sub_self, hJ1]
    rw [add_zero] at h1
    rw [h1, h2]
  obtain ⟨Y, hYper, hY⟩ := exists_periodic_glue (n := m + 1) (T := T) (by simp [T]) hmono hL hper
    (P := P) (fun n s => by simp only [P, hJn, hper, add_sub_add_right_eq_sub]) hjoin
  have hYk (k : ℕ) (s : ℝ) : Y (s + k * L) = Y s := by
    have h1 := hYper.nat_mul k s
    exact h1
  -- the position of a time in the pieces, after a shift by periods
  have hpos (t : ℝ) : ∃ (k n : ℕ), T (n + 1) ≤ t + k * L ∧ t + k * L < T (n + 1 + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((z.2 (J 0) - t) / L)
    have hk' : z.2 (J 0) < t + k * L := by
      have := (div_lt_iff₀ hL).mp hk
      linarith
    obtain ⟨n, hn1, hn2⟩ := exists_interval (T := T) (by simp [T]) ((ht _).le.trans hk'.le) (by
      obtain ⟨l, hl⟩ := exists_nat_gt ((t + k * L) / L)
      refine ⟨l * (m + 1), ?_⟩
      have h1 : T (l * (m + 1)) = l * L := by
        clear hl
        induction l with
        | zero => simp [T]
        | succ l ih =>
          rw [Nat.succ_mul, hper, ih]
          push_cast
          ring
      rw [h1]
      exact (div_lt_iff₀ hL).mp hl)
    have hn0 : n ≠ 0 := fun h => by
      rw [h, hT1] at hn2
      simp only [T, Finset.range_zero, Finset.sum_empty, zero_add] at hn2
      linarith
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact ⟨k, n', hn1, hn2⟩
  have hinside (t : ℝ) (k : Fin 4) : 0 ≤ bary v k (Y t) := by
    obtain ⟨l, n, h1, h2⟩ := hpos t
    rw [← hYk l t, hY (n + 1) _ ⟨h1, h2.le⟩]
    refine (hq _).fold_inside hv (hroom _ _ ⟨by linarith, ?_⟩) k
    rw [hT1 (n + 1)] at h2
    linarith
  have hreflect (t : ℝ) : ReflectsAt v Y t := by
    obtain ⟨l, n, h1, h2⟩ := hpos t
    set t' : ℝ := t + l * L with ht'
    -- it suffices to write the path near the time as a folded line
    have key {c : Point} {ρ : ℝ} (hc : ChartBall v c ρ) {δ : ℝ} (hδ : 0 < δ) {a d : Point}
        (hd : ‖d‖ = 1) (ha : ∀ s ∈ Icc (t' - δ) (t' + δ), Y s = fold v c (a + (s - t') • d)) :
        ReflectsAt v Y t := by
      refine (reflectsAt_of_fold hv hc.chart hc.inside hδ hd (z := a) fun s hs => ?_).1
      rw [← hYk l s, ha _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      congr 3
      rw [ht']
      ring
    rcases h1.lt_or_eq with h3 | h3
    · refine key (hq (J (n + 1))) (δ := min (t' - T (n + 1)) (T (n + 1 + 1) - t'))
        (lt_min (by linarith) (by linarith))
        (a := z.1 (J (n + 1)) + (t' - T (n + 1)) • ν (J (n + 1)))
        (hu (J (n + 1))).1 fun s hs => ?_
      have h4 := min_le_left (t' - T (n + 1)) (T (n + 1 + 1) - t')
      have h5 := min_le_right (t' - T (n + 1)) (T (n + 1 + 1) - t')
      rw [hY (n + 1) s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      simp only [P]
      congr 1
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    · -- the time of a mark
      have h4 := Metric.mem_ball.mp (hz (J (n + 1)))
      set ε : ℝ := (r (J (n + 1)) - dist (z.1 (J (n + 1))) (p (J (n + 1)))) / 2 with hε
      have hε0 : 0 < ε := by linarith
      have hball (σ : ℝ) (hσ : |σ| ≤ ε) :
          z.1 (J (n + 1)) + σ • ν (J (n + 1)) ∈
            Metric.ball (p (J (n + 1))) (r (J (n + 1))) := by
        rw [Metric.mem_ball]
        calc dist (z.1 (J (n + 1)) + σ • ν (J (n + 1))) (p (J (n + 1)))
            ≤ dist (z.1 (J (n + 1)) + σ • ν (J (n + 1))) (z.1 (J (n + 1))) +
              dist (z.1 (J (n + 1))) (p (J (n + 1))) := dist_triangle _ _ _
          _ = |σ| + dist (z.1 (J (n + 1))) (p (J (n + 1))) := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, (hu _).1, mul_one, Real.norm_eq_abs]
          _ < _ := by linarith
      set δ : ℝ := min ε (min (z.2 (J n)) (z.2 (J (n + 1)))) with hδ
      have hδ0 : 0 < δ := lt_min hε0 (lt_min (ht _) (ht _))
      have d1 : δ ≤ ε := min_le_left _ _
      have d2 : δ ≤ z.2 (J n) := (min_le_right _ _).trans (min_le_left _ _)
      have d3 : δ ≤ z.2 (J (n + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      refine key (hp (J (n + 1))) hδ0 (a := z.1 (J (n + 1))) (hu (J (n + 1))).1 fun s hs => ?_
      have hsε : |s - t'| ≤ ε := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rcases le_total t' s with h5 | h5
      · rw [hY (n + 1) s ⟨by linarith, by rw [hT1 (n + 1)]; linarith [hs.2]⟩]
        simp only [P]
        rw [h3]
        exact hright _ _ (hball _ hsε)
      · rw [hY n s ⟨by rw [hT1 n] at h3; linarith [hs.1], by linarith⟩]
        simp only [P]
        have h6 : s - T n = z.2 (J n) + (s - t') := by
          rw [← h3, hT1 n]
          ring
        rw [h6]
        have h7 := hball _ hsε
        rw [hJ1] at h7 ⊢
        exact hleft _ _ h7
  obtain ⟨y, hy, hray⟩ := exists_periodicRay_of_reflectsAt (v := v) (fun t k => hinside t k) hYper
    hreflect
  refine ⟨y, hray, fun j s hs => ?_⟩
  rw [hy, ← hTv, hY j _ ⟨by linarith [hs.1], by rw [hT1, hJv]; linarith [hs.2]⟩]
  simp only [P, hJv, add_sub_cancel_left]

end HearingTetrahedra.Wave.RowEvaluation
