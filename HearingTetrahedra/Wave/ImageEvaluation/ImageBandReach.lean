import HearingTetrahedra.Wave.ImageEvaluation.CarrierAssembly
import HearingTetrahedra.Wave.ImageEvaluation.ImageFamily

/-!
# Image rays of a silent carrier along a segment

Let a ray of a silent carrier with the image law consist of folded pieces, and let `w` be fixed
by the composite of its contact motions. Then every interior point on the segment from its base
point in the direction `w` is the base point of a ray of the carrier with the image law and with
the same initial direction. The set of such parameters is open by the displacement of folded
pieces and closed because limits of image rays are image rays.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace Topology NNReal

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {K : Set Path} {y : Path} {n : ℕ} {T : ℕ → ℝ}
  {d : ℕ → Point} {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- Every folded piece starts along its direction. -/
theorem Unfolding.piece_straight (h : Unfolding v y L n T d M c)
    (hv : AffineIndependent ℝ v) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 δ, y (T j + s) = y (T j) + s • d j := by
  have hT : 0 < T (j + 1) - T j := sub_pos.mpr (h.mono j)
  have hin : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k, 0 < bary v k (y (T j) + s • d j) := by
    refine eventually_all.mpr fun k => ?_
    have hc : Continuous fun s : ℝ => bary v k (y (T j) + s • d j) := by
      unfold bary
      fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < bary v k (y (T j) + (0 : ℝ) • d j)
    rw [zero_smul, add_zero]
    exact h.inside j k
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hin
  refine ⟨min (r / 2) (T (j + 1) - T j), lt_min (by positivity) hT, fun s hs => ?_⟩
  have h1 := (h.piece j (T j + s) ⟨by linarith [hs.1],
    by linarith [hs.2.trans (min_le_right (r / 2) (T (j + 1) - T j))]⟩).1
  rw [add_sub_cancel_left] at h1
  obtain ⟨I, U, e, hch⟩ := h.chart j
  have h2 := hball (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_left (r / 2) (T (j + 1) - T j))])
  rw [h1]
  exact fold_eq hv hch (h.center j) (M := 1) (one_mem _) fun k _ => (h2 k).le

/-- A path made of folded pieces starts along its first direction. -/
theorem Unfolding.start_straight (h : Unfolding v y L n T d M c)
    (hv : AffineIndependent ℝ v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 δ, y s = y 0 + s • d 0 := by
  obtain ⟨δ, hδ, hs⟩ := h.piece_straight hv 0
  rw [h.zero] at hs
  exact ⟨δ, hδ, fun s hs' => by simpa only [zero_add] using hs s hs'⟩

/-- An image ray that stays in the interior up to the time `r` is straight up to this time. -/
private theorem straight_of_interior (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y)
    {r : ℝ} (hr : 0 < r) (hin : ∀ s ∈ Icc 0 r, ∀ k, 0 < bary v k (y s)) :
    ∀ s ∈ Icc 0 r, y s = y 0 + (s / r) • (y r - y 0) := by
  obtain ⟨N, hN, hdist⟩ := exists_motion_of_followsImageLaw hy hlaw (J := ∅) hr.le
    (fun s hs k _ => hin s hs k)
  have h1 : N = 1 := by
    rw [contactGroup, Finset.coe_empty, image_empty, Subgroup.closure_empty,
      Subgroup.mem_bot] at hN
    exact hN
  subst h1
  change dist (y 0) (y r) = r - 0 at hdist
  intro s hs
  rw [eq_lineMap_of_dist (lipschitz_of_periodicRay hy) hdist s hs,
    AffineMap.lineMap_apply_module', sub_zero, sub_zero, add_comm]

/-- A connected set of rays through a ray of a carrier lies in the carrier. -/
private theorem subset_carrier (h : SilentCarrier v L K) {S : Set Path} (hS : IsPreconnected S)
    (hr : S ⊆ rays v L) {y : Path} (hy : y ∈ K) (hyS : y ∈ S) : S ⊆ K := by
  obtain ⟨y₀, -, hK⟩ := h.carrier
  have h1 := hS.subset_connectedComponentIn hyS hr
  rw [← hK] at hy ⊢
  rcases hy with hy | hy
  · exact fun z hz => Or.inl (connectedComponentIn_eq hy ▸ h1 hz)
  · exact fun z hz => Or.inr (connectedComponentIn_eq hy ▸ h1 hz)

/-- The property of the parameter `t` of the segment from the base point of `y` along `w`: a ray
of the carrier with the image law starts there in the direction `d₀`, and its pieces have a
composite motion that fixes `w`. -/
private def Reached (v : Fin 4 → Point) (L : ℝ) (K : Set Path) (p w d₀ : Point) (t : ℝ)
    (z : Path) : Prop :=
  z ∈ K ∧ FollowsImageLaw v z ∧ z 0 = p + t • w ∧
    ∃ (n : ℕ) (T : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
      Unfolding v z L n T d M c ∧ d 0 = d₀ ∧ (holonomy M n).linearIsometryEquiv w = w

private theorem reached_near (h : SilentCarrier v L K) {p w d₀ : Point} {t : ℝ} {z : Path}
    (hz : Reached v L K p w d₀ t z) : ∀ᶠ t' in 𝓝 t, ∃ z', Reached v L K p w d₀ t' z' := by
  obtain ⟨hzK, -, hz0, n, T, d, M, c, hU, hd, hw⟩ := hz
  obtain ⟨ρ, hρ, Y, hY, hYlip⟩ := hU.exists_displaced h.independent z.continuous
  set ε := ρ / (‖w‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  set B := Ioo (t - ε) (t + ε) with hB
  have hadm : ∀ t' ∈ B, ‖(t' - t) • w‖ < ρ ∧
      (holonomy M n).linearIsometryEquiv ((t' - t) • w) = (t' - t) • w := by
    intro t' ht'
    refine ⟨?_, by rw [map_smul, hw]⟩
    have h1 : |t' - t| < ε := by
      rw [abs_lt]
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    rw [norm_smul, Real.norm_eq_abs]
    calc |t' - t| * ‖w‖ ≤ |t' - t| * (‖w‖ + 1) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < ε * (‖w‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ρ := by
          rw [hε]
          field_simp
  -- the family is continuous
  let γ : B → Path := fun t' => Y (((t' : ℝ) - t) • w)
  have hγ : Continuous γ := by
    refine ContinuousMap.continuous_of_continuous_uncurry γ ?_
    refine continuous_prod_of_continuous_lipschitzWith (fun x : B × ℝ => γ x.1 x.2) ‖w‖₊
      (fun a => (γ a).continuous) fun s => LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := hadm a a.2
    have h2 := hadm b b.2
    refine (hYlip _ _ h1.1 h1.2 h2.1 h2.2 s).trans_eq ?_
    rw [coe_nnnorm, Subtype.dist_eq, Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, mul_comm, sub_sub_sub_cancel_right]
  have hpre : IsPreconnected (range γ) := by
    have : PreconnectedSpace B := Subtype.preconnectedSpace (isPreconnected_Ioo)
    exact isPreconnected_range hγ
  have hrays : range γ ⊆ rays v L := by
    rintro _ ⟨a, rfl⟩
    exact (hY _ (hadm a a.2).1 (hadm a a.2).2).1
  have htB : t ∈ B := ⟨by linarith, by linarith⟩
  have hzγ : z ∈ range γ := by
    refine ⟨⟨t, htB⟩, ContinuousMap.ext fun s => ?_⟩
    have h1 := (hY _ (hadm t htB).1 (hadm t htB).2).2.2.2.2 s
    rw [sub_self, zero_smul, norm_zero, dist_le_zero] at h1
    change Y ((t - t) • w) s = z s
    rw [sub_self, zero_smul]
    exact h1
  have hsub := subset_carrier h hpre hrays hzK hzγ
  filter_upwards [Ioo_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)]
    with t' ht'
  obtain ⟨-, hlaw', hU', h0, -⟩ := hY _ (hadm t' ht').1 (hadm t' ht').2
  refine ⟨_, hsub ⟨⟨t', ht'⟩, rfl⟩, hlaw', ?_, n, T, d, M, c, hU', hd, hw⟩
  change Y ((t' - t) • w) 0 = p + t' • w
  rw [h0, hz0, sub_smul]
  abel

/-- The composite of the motions of a chain of pieces brings the start of a path closer than the
period if every motion keeps the distance of its piece. -/
private theorem dist_holonomy_le (hU : Unfolding v y L n T d M c) {z : Path}
    (hz : Function.Periodic z L)
    (h : ∀ j < n, dist (z (T j)) (M j (z (T (j + 1)))) = T (j + 1) - T j) :
    dist (z 0) (holonomy M n (z 0)) ≤ L := by
  have hn : T n = L := by
    have h1 := hU.time_period 0
    rwa [zero_add, hU.zero, zero_add] at h1
  have h1 := dist_le_range_sum_dist (fun j => holonomy M j (z (T j))) n
  have h2 : ∑ j ∈ Finset.range n, dist (holonomy M j (z (T j)))
      (holonomy M (j + 1) (z (T (j + 1)))) = ∑ j ∈ Finset.range n, (T (j + 1) - T j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    change dist (holonomy M j (z (T j))) (holonomy M j (M j (z (T (j + 1))))) = _
    rw [(holonomy M j).dist_map]
    exact h j (Finset.mem_range.mp hj)
  rw [h2, Finset.sum_range_sub, hn, hU.zero, sub_zero] at h1
  have h3 : z L = z 0 := by simpa using hz 0
  rw [h3] at h1
  exact h1

/-- A point that the composite moves by at most the period differs from the start by a vector fixed
by the linear part. -/
private theorem linear_fixes_of_dist
    (hU : Unfolding v y L n T d M c) {x : Point} (h : dist x (holonomy M n x) ≤ L) :
    (holonomy M n).linearIsometryEquiv (x - y 0) = x - y 0 := by
  set A := (holonomy M n).linearIsometryEquiv with hA
  set u := x - y 0 with hu
  have hd : A (d 0) = d 0 := by
    have h1 := hU.holonomy_dir n
    have h2 := hU.dir_period 0
    rw [zero_add] at h2
    rwa [h2] at h1
  have h1 : holonomy M n x - x = (A u - u) + L • d 0 := by
    have h2 : x = y 0 + u := by rw [hu]; abel
    conv_lhs => rw [h2]
    rw [motion_add, hU.holonomy_return]
    abel
  have h3 : ⟪A u - u, d 0⟫ = 0 := by
    rw [inner_sub_left]
    conv_lhs => arg 1; rw [← hd]
    rw [A.inner_map_map, sub_self]
  have h4 : ‖holonomy M n x - x‖ ^ 2 = ‖A u - u‖ ^ 2 + L ^ 2 := by
    rw [h1, norm_add_sq_real, real_inner_smul_right, h3, norm_smul, hU.norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h5 : ‖holonomy M n x - x‖ ^ 2 ≤ L ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← dist_eq_norm, dist_comm]
    exact h
  have h6 : ‖A u - u‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h6))

/-- **Nearby image rays.** A ray of a silent carrier with the image law and an interior base
point consists of folded pieces whose composite motion fixes, along every ultrafilter of image
rays of the carrier that converges to it, the differences of the base points. -/
theorem exists_unfolding_near (h : SilentCarrier v L K) {z : Path} (hzK : z ∈ K)
    (hzlaw : FollowsImageLaw v z) (hzin : ∀ k, 0 < bary v k (z 0)) :
    ∃ (m : ℕ) (T₁ : ℕ → ℝ) (d₁ : ℕ → Point) (M₁ : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c₁ : ℕ → Point),
      Unfolding v z L m T₁ d₁ M₁ c₁ ∧
        ∀ {ι : Type} (U : Ultrafilter ι) (Z : ι → Path), Tendsto Z U (𝓝 z) →
          (∀ᶠ i in (U : Filter ι), Z i ∈ K ∧ FollowsImageLaw v (Z i)) →
          ∀ᶠ i in (U : Filter ι),
            (holonomy M₁ m).linearIsometryEquiv (Z i 0 - z 0) = Z i 0 - z 0 := by
  have hv := h.independent
  have hzr : PeriodicRay v L z := carrier_subset h.carrier hzK
  obtain ⟨m, τ, x, hτ, hx, hcen, hoff, hU₁⟩ :=
    exists_places_unfolding hv h.pos hzr hzlaw (h.hasChart hzK) hzin
  have hm := fun j : Fin (m + 1) =>
    exists_motion_of_followsImageLaw hzr hzlaw (hτ j).le (hoff j)
  choose N₀ hN₀ hdist₀ using hm
  obtain ⟨T₀, d₀, M₀, c₀, hU₀, -⟩ := hU₁ N₀ fun j => ⟨hN₀ j, hdist₀ j⟩
  -- the motions that keep the lengths of the pieces are unique for this ray
  have huniq : ∀ (N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point),
      (∀ j, N j ∈ contactGroup v (contactFaces v (x j)) ∧
        dist (z (τ j)) (N j (z (τ (j + 1)))) = τ (j + 1) - τ j) → N = N₀ := by
    intro N hN
    obtain ⟨T, d, M, c, hU, -, hM, hT, -⟩ := hU₁ N hN
    obtain ⟨T', d', M', c', hU', -, hM', hT', -⟩ := hU₁ N₀ fun j => ⟨hN₀ j, hdist₀ j⟩
    funext j
    have hj := j.isLt
    have hd : d j = d' j := by
      obtain ⟨δ, hδ, h1⟩ := hU.piece_straight hv j
      obtain ⟨δ', hδ', h2⟩ := hU'.piece_straight hv j
      have h3 : 0 < min δ δ' := lt_min hδ hδ'
      have h4 := h1 _ ⟨h3.le, min_le_left _ _⟩
      have h5 := h2 _ ⟨h3.le, min_le_right _ _⟩
      rw [hT j hj.le] at h4
      rw [hT' j hj.le, h4] at h5
      exact smul_right_injective Point h3.ne' (add_left_cancel h5)
    have h1 := hU.join j
    have h2 := hU'.join j
    rw [hM, hT j hj.le, hT (j + 1) hj] at h1
    rw [hM', hT' j hj.le, hT' (j + 1) hj, ← hd] at h2
    have hfix : ((N₀ j)⁻¹ * N j) (z (τ (j + 1))) = z (τ (j + 1)) := by
      change (N₀ j)⁻¹ (N j (z (τ (j + 1)))) = _
      rw [h1, ← h2]
      change ((N₀ j)⁻¹ * N₀ j) (z (τ (j + 1))) = _
      rw [inv_mul_cancel]
      rfl
    have hopen : z (τ (j + 1)) ∈ openCone v (x j) := fun k _ => by
      have := hU.inside (j + 1) k
      rwa [hT (j + 1) hj] at this
    obtain ⟨I, U, e, hch⟩ := hx j
    have := motion_eq_one hv hch (hcen j) (mul_mem (inv_mem (hN₀ j)) (hN j).1) hopen
      (hfix.symm ▸ hopen)
    exact (inv_mul_eq_one.mp this).symm
  obtain ⟨T, d, M, c, hU, -, hM, hT, -⟩ := hU₁ N₀ fun j => ⟨hN₀ j, hdist₀ j⟩
  refine ⟨m + 1, T, d, M, c, hU, fun {ι} U Z hZz hZ => ?_⟩
  have heval (a : ℝ) : Tendsto (fun i => Z i a) (U : Filter ι) (𝓝 (z a)) :=
    ((continuous_eval_const a).tendsto z).comp hZz
  have hmaps : ∀ {a b : ℝ} {W : Set Point}, IsOpen W → (∀ s ∈ Icc a b, z s ∈ W) →
      ∀ᶠ i in (U : Filter ι), ∀ r ∈ Icc a b, Z i r ∈ W := by
    intro a b W hW hz
    exact hZz.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hW).mem_nhds hz)
  -- nearby rays keep the lengths of the pieces
  have hlen : ∀ j : Fin (m + 1), ∀ᶠ i in (U : Filter ι),
      dist (Z i (τ j)) (N₀ j (Z i (τ (j + 1)))) = τ (j + 1) - τ j := by
    have hex : ∀ j : Fin (m + 1), ∃ N ∈ contactGroup v (contactFaces v (x j)),
        ∀ᶠ i in (U : Filter ι),
          dist (Z i (τ j)) (N (Z i (τ (j + 1)))) = τ (j + 1) - τ j := by
      intro j
      set J := contactFaces v (x j) with hJ
      obtain ⟨I, Uc, e, hch⟩ := hx j
      have hfin := finite_contactGroup hch
      have hZoff := hmaps (isOpen_offFaces (J : Set Face)) (hoff j)
      have h1 : ∀ᶠ i in (U : Filter ι), ∃ N ∈ (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point)),
          dist (Z i (τ j)) (N (Z i (τ (j + 1)))) = τ (j + 1) - τ j := by
        filter_upwards [hZoff, hZ] with i hi hi'
        exact exists_motion_of_followsImageLaw (carrier_subset h.carrier hi'.1) hi'.2
          (hτ j).le hi
      have h2 : ∀ᶠ i in (U : Filter ι), i ∈ ⋃ N ∈ (contactGroup v J :
          Set (Point ≃ᵃⁱ[ℝ] Point)), {i | dist (Z i (τ j)) (N (Z i (τ (j + 1)))) =
            τ (j + 1) - τ j} := h1.mono fun i ⟨N, hN, he⟩ => mem_biUnion hN he
      exact (Ultrafilter.finite_biUnion_mem_iff hfin).mp h2
    choose N hN hNev using hex
    have hNz : ∀ j : Fin (m + 1), dist (z (τ j)) (N j (z (τ (j + 1)))) = τ (j + 1) - τ j := by
      intro j
      refine tendsto_nhds_unique ((heval (τ j)).dist
        (((N j).continuous.tendsto _).comp (heval (τ (j + 1))))) ?_
      exact tendsto_const_nhds.congr' ((hNev j).mono fun i hi => hi.symm)
    have h3 := huniq N fun j => ⟨hN j, hNz j⟩
    exact fun j => h3 ▸ hNev j
  filter_upwards [eventually_all.mpr hlen, hZ] with i hi hi'
  refine linear_fixes_of_dist hU (dist_holonomy_le hU
    (PeriodicRay.periodic (carrier_subset h.carrier hi'.1)) fun j hj => ?_)
  have h2 := hi ⟨j, hj⟩
  rw [← hM ⟨j, hj⟩] at h2
  rw [hT j hj.le, hT (j + 1) hj]
  exact h2

/-- **Image rays along a fixed direction.** Every interior point `y 0 + w`, with `w` fixed by the
composite of the motions of the pieces of an image ray `y` of a silent carrier, is the base point
of an image ray of the carrier with the same initial direction. -/
theorem exists_ray_along (closed : ImageLawClosed) (h : SilentCarrier v L K) (hK : IsCompact K)
    (hy : y ∈ K) (hlaw : FollowsImageLaw v y) (hU : Unfolding v y L n T d M c) {w : Point}
    (hw : (holonomy M n).linearIsometryEquiv w = w) (hin : ∀ k, 0 < bary v k (y 0 + w)) :
    ∃ y' ∈ K, FollowsImageLaw v y' ∧ y' 0 = y 0 + w ∧
      ∃ (n' : ℕ) (T' : ℕ → ℝ) (d' : ℕ → Point) (M' : ℕ → Point ≃ᵃⁱ[ℝ] Point)
        (c' : ℕ → Point), Unfolding v y' L n' T' d' M' c' ∧ d' 0 = d 0 ∧
          (holonomy M' n').linearIsometryEquiv w = w := by
  have hv := h.independent
  set p := y 0 with hp
  set S : Set ℝ := {t | ∃ z, Reached v L K p w (d 0) t z} with hS
  have h0 : (0 : ℝ) ∈ S :=
    ⟨y, hy, hlaw, by rw [zero_smul, add_zero], n, T, d, M, c, hU, rfl, hw⟩
  have hinside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 < bary v k (p + t • w) := by
    intro t ht k
    have h1 : p + t • w = (1 - t) • p + t • (p + w) := by module
    have h2 : 0 < bary v k p := by
      have := hU.inside 0 k
      rwa [hU.zero] at this
    rw [h1, OrbitCover.bary_combination k p (p + w) (by ring)]
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3]
      simpa using h2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) h2.le)
        (mul_pos h3 (hin k))
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Icc (0 : ℝ) 1 :=
      isClosed_Icc.closure_subset (closure_mono inter_subset_right ht)
    refine ⟨?_, htI⟩
    by_cases htS : t ∈ S ∩ Icc 0 1
    · exact htS.1
    have hne : (𝓝[S ∩ Icc 0 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
    set U : Ultrafilter ℝ := Ultrafilter.of (𝓝[S ∩ Icc 0 1] t) with hUdef
    have hUle : (U : Filter ℝ) ≤ 𝓝[S ∩ Icc 0 1] t := Ultrafilter.of_le _
    have hUt : Tendsto id (U : Filter ℝ) (𝓝 t) := hUle.trans nhdsWithin_le_nhds
    classical
    let Z : ℝ → Path := fun s => if hs : s ∈ S then hs.choose else y
    have hZ : ∀ᶠ s in (U : Filter ℝ), Reached v L K p w (d 0) s (Z s) ∧ s ≠ t := by
      have hmem : ∀ᶠ s in (U : Filter ℝ), s ∈ S ∩ Icc 0 1 := hUle self_mem_nhdsWithin
      refine hmem.mono fun s hs => ?_
      refine ⟨?_, fun he => htS (he ▸ hs)⟩
      have : Z s = hs.1.choose := dif_pos hs.1
      rw [this]
      exact hs.1.choose_spec
    obtain ⟨z, hzK, hz⟩ := hK.ultrafilter_le_nhds (U.map Z) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact hZ.mono fun s hs => hs.1.1)
    have hZz : Tendsto Z (U : Filter ℝ) (𝓝 z) := hz
    have heval (a : ℝ) : Tendsto (fun s => Z s a) (U : Filter ℝ) (𝓝 (z a)) :=
      ((continuous_eval_const a).tendsto z).comp hZz
    have hzr : PeriodicRay v L z := carrier_subset h.carrier hzK
    have hzlaw : FollowsImageLaw v z := by
      by_contra hno
      obtain ⟨V, hV, hzV, hVno⟩ := closed v L z hzr (h.hasChart hzK) hno
      obtain ⟨s, hs1, hs2⟩ := ((hZz.eventually (hV.mem_nhds hzV)).and hZ).exists
      exact hVno _ ⟨carrier_subset h.carrier hs2.1.1, hs1⟩ hs2.1.2.1
    have hz0 : z 0 = p + t • w := by
      refine tendsto_nhds_unique (heval 0) ?_
      have h1 : Tendsto (fun s : ℝ => p + s • w) (U : Filter ℝ) (𝓝 (p + t • w)) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto t).comp hUt
      exact h1.congr' (hZ.mono fun s hs => hs.1.2.2.1.symm)
    have hzin : ∀ k, 0 < bary v k (z 0) := hz0 ▸ hinside t htI
    obtain ⟨m, T₁, d₁, M₁, c₁, hU₁, hnear⟩ := exists_unfolding_near h hzK hzlaw hzin
    have hmaps : ∀ {a b : ℝ} {W : Set Point}, IsOpen W → (∀ s ∈ Icc a b, z s ∈ W) →
        ∀ᶠ s in (U : Filter ℝ), ∀ r ∈ Icc a b, Z s r ∈ W := by
      intro a b W hW hz
      exact hZz.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hW).mem_nhds hz)
    have hw₁ : (holonomy M₁ m).linearIsometryEquiv w = w ∧ d₁ 0 = d 0 := by
      constructor
      · have hfixes := hnear U Z hZz (hZ.mono fun s hs => ⟨hs.1.1, hs.1.2.1⟩)
        obtain ⟨s, hs, hs'⟩ := (hfixes.and hZ).exists
        rw [hs'.1.2.2.1, hz0, show p + s • w - (p + t • w) = (s - t) • w by module,
          map_smul] at hs
        exact smul_right_injective Point (sub_ne_zero.mpr hs'.2) hs
      · -- the initial directions agree
        have hin0 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k, 0 < bary v k (z r) := by
          refine eventually_all.mpr fun k => ?_
          have hc : Continuous fun r : ℝ => bary v k (z r) := by
            unfold bary
            fun_prop
          exact hc.continuousAt.eventually (lt_mem_nhds (hzin k))
        obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hin0
        obtain ⟨δ, hδ, hstr⟩ := hU₁.start_straight hv
        set r := ρ / 2 with hr
        have hr0 : 0 < r := by positivity
        have hzr_in : ∀ a ∈ Icc (0 : ℝ) r, ∀ k, 0 < bary v k (z a) := fun a ha => by
          refine hball ?_
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
          exact ha.2.trans_lt (by rw [hr]; linarith)
        have hW : IsOpen {x : Point | ∀ k, 0 < bary v k x} := by
          have h1 : {x : Point | ∀ k, 0 < bary v k x} = offFaces v ∅ := by
            ext x
            simp [offFaces]
          rw [h1]
          exact isOpen_offFaces _
        have hZr : ∀ᶠ s in (U : Filter ℝ), Z s r = Z s 0 + r • d 0 := by
          filter_upwards [hmaps hW hzr_in, hZ] with s hs hs'
          obtain ⟨-, hslaw, -, n₂, T₂, d₂, M₂, c₂, hU₂, hd₂, -⟩ := hs'.1
          obtain ⟨δ₂, hδ₂, hstr₂⟩ := hU₂.start_straight hv
          have hline := straight_of_interior (carrier_subset h.carrier hs'.1.1) hslaw hr0 hs
          set a := min δ₂ r with ha
          have ha0 : 0 < a := lt_min hδ₂ hr0
          have h1 := hline a ⟨ha0.le, min_le_right _ _⟩
          rw [hstr₂ a ⟨ha0.le, min_le_left _ _⟩, hd₂] at h1
          have h2 := congrArg (fun x => (r / a) • x) (add_left_cancel h1)
          simp only [smul_smul] at h2
          rw [show r / a * a = r by field_simp, show r / a * (a / r) = 1 by field_simp,
            one_smul] at h2
          rw [h2]
          abel
        have hzr' : z r = z 0 + r • d 0 :=
          tendsto_nhds_unique (heval r) (((heval 0).add_const _).congr'
            (hZr.mono fun s hs => hs.symm))
        have hline := straight_of_interior hzr hzlaw hr0 hzr_in
        set a := min δ r with ha
        have ha0 : 0 < a := lt_min hδ hr0
        have h1 := hline a ⟨ha0.le, min_le_right _ _⟩
        rw [hstr a ⟨ha0.le, min_le_left _ _⟩, hzr', add_sub_cancel_left, smul_smul,
          div_mul_cancel₀ _ hr0.ne'] at h1
        exact smul_right_injective Point ha0.ne' (add_left_cancel h1)
    exact ⟨z, hzK, hzlaw, hz0, m, T₁, d₁, M₁, c₁, hU₁, hw₁.2, hw₁.1⟩
  have hall : Icc (0 : ℝ) 1 ⊆ S := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsWithin h0 fun t ht => ?_
    obtain ⟨z, hz⟩ := ht.1
    exact mem_nhdsWithin_of_mem_nhds (reached_near h hz)
  obtain ⟨z, hzK, hzlaw, hz0, hrest⟩ := hall (right_mem_Icc.mpr zero_le_one)
  exact ⟨z, hzK, hzlaw, by rw [hz0, one_smul], hrest⟩

end HearingTetrahedra.Wave.ImageEvaluation
