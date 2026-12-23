import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedSymmetry
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundMotion
import HearingTetrahedra.Wave.ImageEvaluation.SilentCarriers
import HearingTetrahedra.Wave.ImageEvaluation.VertexLength

/-!
# Rays of silent carriers run along no edge

A ray that stays on two faces during an interval moves on their common line with unit speed
until it reaches a vertex, in both directions of time. At a period at most the first active time
a ray visits at most one vertex.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path} {J : Finset Face}

/-- **A leg on the faces of `J`.** While a ray meets only the faces of `J`, if it lies on all these
faces for a while then it moves uniformly on their intersection. -/
theorem exists_uniform_of_on_faces (hy : PeriodicRay v L y) {a e b : ℝ} (hae : a < e)
    (heb : e ≤ b) (hW : ∀ t ∈ Icc a b, y t ∈ offFaces v (J : Set Face))
    (hface : ∀ t ∈ Icc a e, ∀ k ∈ J, bary v k (y t) = 0) :
    ∃ p : Point, ‖p‖ = 1 ∧ (∀ k ∈ J, ⟪grad v k, p⟫ = 0) ∧
      ∀ t ∈ Icc a b, y t = y a + (t - a) • p := by
  obtain ⟨Γ, hΓ, -, hs⟩ := hy
  have hab : a ≤ b := hae.le.trans heb
  have hW' : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v (J : Set Face) := fun t ht => by
    rw [hs]
    exact hW t ht
  have hq : ∀ k ∈ J, bary v k (y a) = 0 := hface a ⟨le_rfl, hae.le⟩
  obtain ⟨m, n, r⟩ := PeriodicTrace.radial_motion hΓ hq hW'
  set P := (gradSpan v J).starProjection with hP
  have hmem (z : Point) (hz : ∀ k ∈ J, ⟪grad v k, z⟫ = 0) : z ∈ (gradSpan v J)ᗮ := by
    have h1 : gradSpan v J ≤ (ℝ ∙ z)ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hz k hk)
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h1 hu)
  have hzero (t : ℝ) (ht : t ∈ Icc a e) : P (y t - y a) = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).mpr (hmem _ fun k hk => ?_)
    rw [← bary_sub, hface t ht k hk, hq k hk, sub_zero]
  have hquad (t : ℝ) (ht : t ∈ Icc a e) : 2 * m * (t - a) + n * (t - a) ^ 2 = 0 := by
    have h := (r t ⟨ht.1, ht.2.trans heb⟩).2.2
    rw [hs, hs, hzero t ht, sub_self, map_zero, norm_zero] at h
    linarith
  have h1 := hquad e ⟨hae.le, le_rfl⟩
  have h2 := hquad ((a + e) / 2) ⟨by linarith, by linarith⟩
  have hd : (e - a) ≠ 0 := (sub_pos.mpr hae).ne'
  have hn : n = 0 := by
    have h3 : n * (e - a) ^ 2 = 0 := by linear_combination 2 * h1 - 4 * h2
    exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hd)
  have hm : m = 0 := by
    have h3 : m * (e - a) = 0 := by
      rw [hn] at h1
      linarith
    exact (mul_eq_zero.mp h3).resolve_right hd
  set p := momentum Γ a with hp
  have hpP : P p = 0 := by
    have h := (r a ⟨le_rfl, hab⟩).1
    rw [hn] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  have hpm : p ∈ (gradSpan v J)ᗮ := (Submodule.starProjection_apply_eq_zero_iff _).mp hpP
  refine ⟨p, norm_momentum hΓ a, fun k hk =>
    Submodule.inner_right_of_mem_orthogonal (grad_mem_gradSpan hk) hpm, fun t ht => ?_⟩
  have htm : y t - y a ∈ (gradSpan v J)ᗮ := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).mp ?_
    have h := (r t ht).2.2
    rw [hs, hs, hm, hn] at h
    have h0 : P (y a - y a) = 0 := by rw [sub_self, map_zero]
    rw [h0, norm_zero] at h
    have h3 : ‖P (y t - y a)‖ ^ 2 = 0 := by
      rw [h]
      ring
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have hdm : y t - y a - (t - a) • p ∈ (gradSpan v J)ᗮ :=
    Submodule.sub_mem _ htm (Submodule.smul_mem _ _ hpm)
  have h4 := (tangential_motion hΓ hdm hW' t ht).2
  rw [hs, hs, ← hp] at h4
  have h3 : ⟪y t - y a - (t - a) • p, y t - y a - (t - a) • p⟫ = 0 := by
    set w := y t - y a - (t - a) • p with hw
    have h5 : ⟪w, w⟫ = ⟪w, y t⟫ - ⟪w, y a⟫ - (t - a) * ⟪w, p⟫ := by
      conv_lhs => arg 2; rw [hw]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right]
    rw [h5, h4]
    ring
  have h5 := sub_eq_zero.mp (inner_self_eq_zero.mp h3)
  rw [← h5]
  abel

/-- A point on three faces is the fourth vertex. -/
theorem exists_vertex_of_three_le_card (hv : AffineIndependent ℝ v) {x : Point}
    (h : 3 ≤ (contactFaces v x).card) : ∃ m : Face, x = v m := by
  have h4 : (contactFaces v x)ᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    lia
  obtain ⟨m, hm⟩ : ∃ m : Face, ∀ k, k ≠ m → bary v k x = 0 := by
    rcases (contactFaces v x)ᶜ.eq_empty_or_nonempty with h0 | ⟨m, hm⟩
    · refine ⟨0, fun k _ => ?_⟩
      have h1 : k ∈ contactFaces v x := by
        by_contra hk
        have h2 := Finset.mem_compl.mpr hk
        rw [h0] at h2
        exact absurd h2 (Finset.notMem_empty k)
      exact (Finset.mem_filter.mp h1).2
    · refine ⟨m, fun k hk => ?_⟩
      have h1 : k ∈ contactFaces v x := by
        by_contra hk'
        exact hk (Finset.card_le_one.mp h4 k (Finset.mem_compl.mpr hk') m hm)
      exact (Finset.mem_filter.mp h1).2
  refine ⟨m, ?_⟩
  have hone : bary v m x = 1 := by
    have h1 := bary_sum v x
    rwa [Finset.sum_eq_single m (fun k _ hk => hm k hk) (by simp)] at h1
  have horth (k : Face) : ⟪grad v k, x - v m⟫ = 0 := by
    rw [← bary_sub, bary_vertex v hv]
    split_ifs with hk
    · rw [hk, hone, sub_self]
    · rw [hm k hk, sub_zero]
  have hind : LinearIndependent ℝ fun i : Fin 3 => grad v i.succ := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h1 := congrArg (fun z => ⟪z, v i.succ - v 0⟫) hc
    have h2 (j : Fin 3) : ⟪grad v j.succ, v i.succ - v 0⟫ = if j = i then 1 else 0 := by
      rw [← bary_sub, bary_vertex v hv, bary_vertex v hv, if_neg (Fin.succ_ne_zero j), sub_zero]
      simp only [Fin.succ_inj]
    simpa only [sum_inner, real_inner_smul_left, h2, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, inner_zero_left] using h1
  have htop := hind.span_eq_top_of_card_eq_finrank (by simp [Point])
  have h5 : x - v m ∈ (Submodule.span ℝ (range fun i : Fin 3 => grad v i.succ))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact horth _
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h5
  exact sub_eq_zero.mp h5

/-- A leg along an edge reaches a vertex at a later time. -/
private theorem exists_later_vertex (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hy : PeriodicRay v L y) (hJ : 2 ≤ J.card) {x p : Point} (hp : ‖p‖ = 1)
    (hx : ∀ k ∈ J, bary v k x = 0) (hgp : ∀ k ∈ J, ⟪grad v k, p⟫ = 0) {c d : ℝ} (hcd : c < d)
    (hline : ∀ t ∈ Icc c d, y t = x + t • p) :
    ∃ (T : ℝ) (m : Face), d ≤ T ∧ y T = v m ∧ y T = x + T • p := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  have hper := PeriodicRay.periodic hy
  have hnot : ¬ ∀ t ∈ Icc c (c + L), y t = x + t • p := by
    intro h
    have h1 := h c ⟨le_rfl, by linarith⟩
    have h2 := h (c + L) ⟨by linarith, le_rfl⟩
    rw [hper c, h1, add_smul, ← add_assoc, left_eq_add] at h2
    exact (smul_ne_zero hL.ne' hp0) h2
  have hdL : d < c + L := by
    by_contra h
    exact hnot fun t ht => hline t ⟨ht.1, ht.2.trans (not_lt.mp h)⟩
  let S : Set ℝ := {T | T ∈ Icc d (c + L) ∧ ∀ t ∈ Icc c T, y t = x + t • p}
  have hdS : d ∈ S := ⟨⟨le_rfl, hdL.le⟩, hline⟩
  have hbdd : BddAbove S := ⟨c + L, fun T hT => hT.1.2⟩
  set T := sSup S with hT
  have hdT : d ≤ T := le_csSup hbdd hdS
  have hTL : T ≤ c + L := csSup_le ⟨d, hdS⟩ fun u hu => hu.1.2
  have hcT : c < T := hcd.trans_le hdT
  have heq : EqOn y (fun t => x + t • p) (Icc c T) := by
    have h1 : EqOn y (fun t => x + t • p) (Ico c T) := by
      intro t ht
      obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨d, hdS⟩ ht.2
      exact hu.2 t ⟨ht.1, htu.le⟩
    have h2 := h1.closure y.continuous (by fun_prop)
    rwa [closure_Ico hcT.ne] at h2
  have hTlt : T < c + L := by
    refine lt_of_le_of_ne hTL fun h => hnot fun t ht => heq ?_
    rwa [h]
  have hyT : y T = x + T • p := heq ⟨hcT.le, le_rfl⟩
  have hon (t : ℝ) (ht : y t = x + t • p) (k : Face) (hk : k ∈ J) : bary v k (y t) = 0 := by
    have h1 := bary_sub v k (y t) x
    rwa [ht, add_sub_cancel_left, real_inner_smul_right, hgp k hk, hx k hk, mul_zero,
      sub_zero, ← ht] at h1
  have hsub : J ⊆ contactFaces v (y T) := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hon T hyT k hk⟩
  by_cases h3 : 3 ≤ (contactFaces v (y T)).card
  · obtain ⟨m, hm⟩ := exists_vertex_of_three_le_card hv h3
    exact ⟨T, m, hdT, hm, hyT⟩
  exfalso
  have hcard : (contactFaces v (y T)).card ≤ J.card := by omega
  have hJT : J = contactFaces v (y T) := Finset.eq_of_subset_of_card_le hsub hcard
  have hoff : y T ∈ offFaces v (J : Set Face) := fun k hk => by
    refine (PeriodicRay.inside hy T k).lt_of_ne' fun h => hk ?_
    rw [hJT]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((isOpen_offFaces (v := v) (J : Set Face)).preimage y.continuous) T hoff
  obtain ⟨ε, hε, hεr, hεc, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε ≤ T - c ∧ ε ≤ c + L - T := by
    refine ⟨min (r / 2) (min (T - c) (c + L - T)),
      lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hW : ∀ t ∈ Icc (T - ε) (T + ε), y t ∈ offFaces v (J : Set Face) := by
    intro t ht
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - T| ≤ ε).trans_lt hεr
  have hface : ∀ t ∈ Icc (T - ε) T, ∀ k ∈ J, bary v k (y t) = 0 := fun t ht =>
    hon t (heq ⟨by linarith [ht.1], ht.2⟩)
  obtain ⟨p', -, -, h'⟩ := exists_uniform_of_on_faces hy (a := T - ε) (e := T) (b := T + ε)
    (by linarith) (by linarith) hW hface
  have hstart : y (T - ε) = x + (T - ε) • p := heq ⟨by linarith, by linarith⟩
  have hpp : p' = p := by
    have h1 := h' T ⟨by linarith, by linarith⟩
    rw [hyT, hstart, sub_sub_cancel] at h1
    have h2 : ε • p' = ε • p := by
      linear_combination (norm := module) -h1
    exact smul_right_injective Point hε.ne' h2
  have hmem : T + ε ∈ S := by
    refine ⟨⟨by linarith, by linarith⟩, fun t ht => ?_⟩
    rcases le_total t T with h | h
    · exact heq ⟨ht.1, h⟩
    · rw [h' t ⟨by linarith, ht.2⟩, hstart, hpp]
      module
  have := le_csSup hbdd hmem
  linarith

/-- At a period at most the first active time the two ends of an edge are not both visited. -/
theorem not_two_vertices (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) (hy : PeriodicRay v L y) {m n : Face} (hmn : m ≠ n)
    {s t : ℝ} (hm : y s = v m) (hn : y t = v n) : False := by
  have hLm := (productVertex_and_period_eq_of_le_firstActive hv hs hL hle hy ⟨s, hm⟩).2
  have hLn := (productVertex_and_period_eq_of_le_firstActive hv hs hL hle hy ⟨t, hn⟩).2
  have hdist : dist (v m) (v n) ≤ L / 2 := by
    obtain ⟨t', ht', he⟩ := (PeriodicRay.periodic hy).exists_mem_Ico hL t s
    have hlip := lipschitz_of_periodicRay hy
    have h1 := hlip.dist_le_mul s t'
    have h2 := hlip.dist_le_mul (s + L) t'
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    rw [PeriodicRay.periodic hy s] at h2
    rw [← he, hn, hm] at h1 h2
    rw [abs_of_nonpos (by linarith [ht'.1])] at h1
    rw [abs_of_nonneg (by linarith [ht'.2])] at h2
    linarith
  have key (i j : Face) (hij : i ≠ j) (hgi : grad v i ≠ 0) (hLi : L = 2 * altitude v i)
      (hd : dist (v i) (v j) ≤ L / 2) :
      ‖v i - v j‖ • grad v i = ‖grad v i‖ • (v i - v j) := by
    have h1 : ⟪grad v i, v i - v j⟫ = 1 := by
      rw [← bary_sub, bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hij, sub_zero]
    have h2 : ‖grad v i‖ * ‖v i - v j‖ ≤ 1 := by
      rw [← dist_eq_norm]
      have h3 : dist (v i) (v j) ≤ ‖grad v i‖⁻¹ := by
        rw [hLi] at hd
        unfold altitude at hd
        linarith
      calc ‖grad v i‖ * dist (v i) (v j) ≤ ‖grad v i‖ * ‖grad v i‖⁻¹ :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgi)
    refine inner_eq_norm_mul_iff_real.mp (le_antisymm (real_inner_le_norm _ _) ?_)
    rw [h1]
    exact h2
  have hgm : grad v m ≠ 0 := Wave.OrbitCover.grad_ne_zero hv m
  have hgn : grad v n ≠ 0 := Wave.OrbitCover.grad_ne_zero hv n
  have h1 := key m n hmn hgm hLm hdist
  have h2 := key n m hmn.symm hgn hLn (by rwa [dist_comm])
  obtain ⟨k, hkm, hkn⟩ : ∃ k : Face, k ≠ m ∧ k ≠ n := by
    have h : ∀ a b : Fin 4, ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by decide
    exact h m n
  have e1 : ⟪grad v m, v m - v k⟫ = 1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hkm.symm, sub_zero]
  have e2 : ⟪grad v n, v m - v k⟫ = 0 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv, if_neg hmn.symm, if_neg hkn.symm,
      sub_self]
  have f1 := congrArg (fun z => ⟪z, v m - v k⟫) h1
  have f2 := congrArg (fun z => ⟪z, v m - v k⟫) h2
  simp only [real_inner_smul_left, e1, e2, mul_one, mul_zero] at f1 f2
  have hw : ‖v m - v n‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => ?_)
    have h3 := bary_vertex v hv m m
    rw [h, bary_vertex v hv, if_neg hmn, if_pos rfl] at h3
    exact zero_ne_one h3
  have f3 : ⟪v m - v n, v m - v k⟫ = 0 := by
    have h4 := (mul_eq_zero.mp f2.symm).resolve_left (norm_ne_zero_iff.mpr hgn)
    rw [← neg_sub, inner_neg_left, h4, neg_zero]
  rw [f3, mul_zero] at f1
  exact hw f1

/-- **No edge legs.** A periodic ray of period at most the first active time runs along no edge. -/
theorem offEdges_of_periodicRay (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) (hy : PeriodicRay v L y) : OffEdges v y := by
  intro a b hab
  by_contra! hcard
  classical
  obtain ⟨J, hJmem, hJmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun J : Finset Face => ∃ s ∈ Ioo a b, contactFaces v (y s) = J)
    Finset.card
    ⟨contactFaces v (y ((a + b) / 2)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  obtain ⟨s, hsab, hsJ⟩ := (Finset.mem_filter.mp hJmem).2
  have hJ2 : 2 ≤ J.card := hsJ ▸ hcard s hsab
  have hoff : y s ∈ offFaces v (J : Set Face) := fun k hk => by
    refine (PeriodicRay.inside hy s k).lt_of_ne' fun h => hk ?_
    rw [← hsJ]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  have hopen : IsOpen (y ⁻¹' offFaces v (J : Set Face) ∩ Ioo a b) :=
    ((isOpen_offFaces (v := v) (J : Set Face)).preimage y.continuous).inter isOpen_Ioo
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen s ⟨hoff, hsab⟩
  have hW : ∀ t ∈ Icc (s - r / 2) (s + r / 2),
      y t ∈ offFaces v (J : Set Face) ∧ t ∈ Ioo a b := by
    intro t ht
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - s| ≤ r / 2).trans_lt
      (by linarith)
  have hface : ∀ t ∈ Icc (s - r / 2) (s + r / 2), ∀ k ∈ J, bary v k (y t) = 0 := by
    intro t ht k hk
    have hsub : contactFaces v (y t) ⊆ J := by
      intro i hi
      by_contra hiJ
      exact ((hW t ht).1 i hiJ).ne' (Finset.mem_filter.mp hi).2
    have h1 := hJmin (contactFaces v (y t))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, (hW t ht).2, rfl⟩)
    have h2 := Finset.eq_of_subset_of_card_le hsub h1
    rw [← h2] at hk
    exact (Finset.mem_filter.mp hk).2
  obtain ⟨p, hp, hgp, hline⟩ := exists_uniform_of_on_faces hy (a := s - r / 2) (e := s + r / 2)
    (b := s + r / 2) (by linarith) le_rfl (fun t ht => (hW t ht).1) hface
  set c := s - r / 2 with hc
  set d := s + r / 2 with hd
  have hcd : c < d := by
    rw [hc, hd]
    linarith
  set x := y c - c • p with hx
  have hline' (t : ℝ) (ht : t ∈ Icc c d) : y t = x + t • p := by
    rw [hline t ht, hx]
    module
  have hxJ (k : Face) (hk : k ∈ J) : bary v k x = 0 := by
    have h1 := bary_sub v k x (y c)
    rw [show x - y c = -(c • p) by rw [hx]; abel, inner_neg_right, real_inner_smul_right,
      hgp k hk, mul_zero, neg_zero, hface c ⟨le_rfl, hcd.le⟩ k hk, sub_zero] at h1
    exact h1
  obtain ⟨T, m, hT, hTm, hTl⟩ := exists_later_vertex hv hL hy hJ2 hp hxJ hgp hcd hline'
  have hrev : PeriodicRay v L (reversePath y) := (periodicRayTimeSymmetry v L y hy).2
  obtain ⟨T', n, hT', hTn, hTl'⟩ := exists_later_vertex hv hL hrev hJ2 (x := x) (p := -p)
    (by rwa [norm_neg]) hxJ (fun k hk => by rw [inner_neg_right, hgp k hk, neg_zero])
    (c := -d) (d := -c) (by linarith) (fun t ht => by
      rw [show reversePath y t = y (-t) from rfl,
        hline' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      module)
  have hTn' : y (-T') = v n := hTn
  refine not_two_vertices hv hs hL hle hy (m := m) (n := n) (fun hmn => ?_) hTm hTn'
  have h1 : x + T • p = x + T' • (-p) := by
    rw [← hTl, ← hTl', hTm, hTn, hmn]
  rw [smul_neg, ← neg_smul] at h1
  have h2 : (T + T') • p = 0 := by
    rw [add_smul, add_left_cancel h1, neg_smul, neg_add_cancel]
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  have h3 := (smul_eq_zero.mp h2).resolve_right hp0
  linarith

/-- **No ray of a silent carrier has a leg along an edge.** -/
theorem silentRaysOffEdges : SilentRaysOffEdges := fun _ _ _ h _ hy =>
  offEdges_of_periodicRay h.independent h.shape h.pos h.le (carrier_subset h.carrier hy)

end HearingTetrahedra.Wave.ImageEvaluation
