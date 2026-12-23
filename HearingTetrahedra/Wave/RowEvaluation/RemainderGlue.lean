import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.RowEvaluation.RemainderPieces

/-!
# Gluing local forms of a weight along the closed tuples

Suppose that near every closed tuple of a compact family of rays a weight agrees with some
function that does not depend on the positions near the faces. Then one function that does not
depend on these positions agrees with the weight near all closed tuples: the local functions are
glued by a partition that uses only the delays and the marks far from the faces.
-/

noncomputable section

open Filter Set Function
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The function does not depend on a position while this position is near a face. -/
def FaceIndependent (v : Fin 4 → Point) (d : ℝ) {m : ℕ} (Φ : MarkedPoint m → ℝ) : Prop :=
  ∀ (j : Fin (m + 1)) (x : Fin (m + 1) → Point) (t : Fin (m + 1) → ℝ) (a : Point),
    (∃ k, |bary v k a| < d) → (∃ k, |bary v k (x j)| < d) → Φ (update x j a, t) = Φ (x, t)

/-- Independence near the faces persists for a smaller neighbourhood of the faces. -/
theorem FaceIndependent.mono {d d' : ℝ} {m : ℕ} {Φ : MarkedPoint m → ℝ}
    (h : FaceIndependent v d Φ) (hd : d' ≤ d) : FaceIndependent v d' Φ :=
  fun j x t a ⟨k, hk⟩ ⟨l, hl⟩ => h j x t a ⟨k, hk.trans_le hd⟩ ⟨l, hl.trans_le hd⟩

/-- **Gluing along the closed tuples.** -/
theorem exists_faceIndependent (hv : AffineIndependent ℝ v) (hL : 0 < L) {K₀ : Set Path}
    (hK : IsCompact K₀) (hrays : K₀ ⊆ rays v L)
    (hin : ∀ y ∈ K₀, ∃ s, y s ∈ tetrahedronInterior v)
    (hdet : ∀ d : ℝ, 0 < d → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ K₀, ∀ y' ∈ K₀, ∀ s h : ℝ, 0 < h → h < η₀ →
      Deep v d (y s) → Deep v d (y (s + h)) → y s = y' s → y (s + h) = y' (s + h) → y = y')
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ d η : ℝ, 0 < d ∧ 0 < η ∧ ∀ (m : ℕ) (R : MarkedPoint m → ℝ) (T : Set (Fin (m + 1) → ℝ)),
      IsCompact T → (∀ s ∈ T, (∀ j, 0 < s j ∧ s j < η) ∧ ∑ j, s j = L) →
      (∀ y ∈ K₀, ∀ s ∈ T, ∃ Ψ : MarkedPoint m → ℝ, ContDiff ℝ ∞ Ψ ∧ FaceIndependent v d₀ Ψ ∧
        R =ᶠ[𝓝 (fun j => y (markTime s j), s)] Ψ) →
      ∃ Φ : MarkedPoint m → ℝ, ContDiff ℝ ∞ Φ ∧ FaceIndependent v d Φ ∧
        ∀ y ∈ K₀, ∀ s ∈ T, R =ᶠ[𝓝 (fun j => y (markTime s j), s)] Φ := by
  classical
  obtain ⟨d₁, ℓ, hd₁, hℓ, hdeep⟩ := exists_deep_interval hv hL hK hrays hin
  set d : ℝ := min d₁ d₀ with hddef
  have hd : 0 < d := lt_min hd₁ hd₀
  set G : ℝ := 1 + ∑ k, ‖grad v k‖ with hG
  have hG0 : 0 < G := by positivity
  have hbary (k : Fin 4) (a b : Point) : |bary v k a - bary v k b| ≤ G * ‖a - b‖ := by
    have h1 : ‖grad v k‖ ≤ G := by
      have h2 := Finset.single_le_sum (f := fun k => ‖grad v k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)
      linarith
    rw [bary_sub]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hGd : G * (d / (4 * G)) = d / 4 := by field_simp
  obtain ⟨η₀, hη₀, hdet'⟩ := hdet d hd
  set η : ℝ := min (ℓ / 4) η₀ with hηdef
  have hη : 0 < η := lt_min (by positivity) hη₀
  refine ⟨d / 2, η, half_pos hd, hη, fun m R T hT hTs hloc => ?_⟩
  have hηℓ : 3 * η < ℓ := by
    have h : η ≤ ℓ / 4 := min_le_left _ _
    linarith
  have hηη₀ : η ≤ η₀ := min_le_right _ _
  -- the closed tuples
  let Z : Path × (Fin (m + 1) → ℝ) → MarkedPoint m := fun a =>
    (fun j => a.1 (markTime a.2 j), a.2)
  have hZ : Continuous Z := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_snd
    have h1 : Continuous fun a : Path × (Fin (m + 1) → ℝ) => markTime a.2 j := by
      unfold markTime
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
    exact continuous_eval.comp (continuous_fst.prodMk h1)
  set C : Set (MarkedPoint m) := Z '' (K₀ ×ˢ T) with hC
  have hCc : IsCompact C := (hK.prod hT).image hZ
  have hCmem : ∀ c : C, ∃ y ∈ K₀, ∃ s ∈ T, Z (y, s) = c := fun c => by
    obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, he⟩ := c.2
    exact ⟨y, hy, s, hs, he⟩
  choose Y hY S hS hZc using hCmem
  have hpos (c : C) (j : Fin (m + 1)) : (c : MarkedPoint m).1 j = Y c (markTime (S c) j) := by
    rw [← hZc c]
  have hdel (c : C) : (c : MarkedPoint m).2 = S c := by
    rw [← hZc c]
  -- the local forms
  have hΨ (c : C) : ∃ Ψ : MarkedPoint m → ℝ, ContDiff ℝ ∞ Ψ ∧ FaceIndependent v d₀ Ψ ∧
      R =ᶠ[𝓝 (c : MarkedPoint m)] Ψ := by
    obtain ⟨Ψ, h1, h2, h3⟩ := hloc (Y c) (hY c) (S c) (hS c)
    refine ⟨Ψ, h1, h2, ?_⟩
    rw [← hZc c]
    exact h3
  choose Ψ hΨs hΨi hΨe using hΨ
  have hball (c : C) : ∃ ε > 0, ∀ z, dist z (c : MarkedPoint m) < ε → R =ᶠ[𝓝 z] Ψ c := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (hΨe c).eventually_nhds
    exact ⟨ε, hε, fun z hz => h hz⟩
  choose ε hε hεR using hball
  -- the deep marks determine the closed tuple
  let D (c : C) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j => Deep v d ((c : MarkedPoint m).1 j)
  have huniq (c : C) : ∀ z ∈ C, z.2 = S c → (∀ j ∈ D c, z.1 j = (c : MarkedPoint m).1 j) →
      z = c := by
    rintro _ ⟨⟨y', s'⟩, ⟨hy', _⟩, rfl⟩ h2 h1
    have hs' : s' = S c := h2
    subst hs'
    obtain ⟨a, ha0, haL, hdp⟩ := hdeep (Y c) (hY c)
    obtain ⟨i, hi1, hi2⟩ := exists_consecutive_marks (hTs _ (hS c)).1 (hTs _ (hS c)).2 ha0 haL
      (show 3 * η < a + ℓ - a by linarith)
    have hsi := (hTs _ (hS c)).1 i.castSucc
    have hmono : markTime (S c) i.castSucc ≤ markTime (S c) i.succ := by
      rw [markTime_succ]
      linarith
    have hD (j : Fin (m + 1)) (h3 : markTime (S c) j ∈ Icc a (a + ℓ)) :
        Deep v d (Y c (markTime (S c) j)) ∧
          Y c (markTime (S c) j) = y' (markTime (S c) j) := by
      have h4 : Deep v d (Y c (markTime (S c) j)) := fun k =>
        (min_le_left _ _).trans (hdp _ h3 k)
      refine ⟨h4, ?_⟩
      have h5 := h1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpos]⟩)
      rw [hpos] at h5
      exact h5.symm
    have h6 := hD i.castSucc ⟨hi1, hmono.trans hi2⟩
    have h7 := hD i.succ ⟨hi1.trans hmono, hi2⟩
    rw [markTime_succ] at h7
    have h8 := hdet' (Y c) (hY c) y' hy' _ _ hsi.1 (hsi.2.trans_le hηη₀) h6.1 h7.1 h6.2 h7.2
    rw [← h8]
    exact hZc c
  have hsep (c : C) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ C, ‖z.2 - S c‖ ≤ ρ →
      (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ ρ) →
        dist z (c : MarkedPoint m) < ε c := by
    set F : Set (MarkedPoint m) := C ∩ {z | ε c ≤ dist z (c : MarkedPoint m)} with hF
    have hFc : IsCompact F :=
      hCc.inter_right (isClosed_le continuous_const (by fun_prop))
    let φ : MarkedPoint m → ℝ := fun z =>
      ‖z.2 - S c‖ + ∑ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖
    have hφ : Continuous φ := by
      refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)
      exact (((continuous_apply j).comp continuous_fst).sub continuous_const).norm
    have hφpos : ∀ z ∈ F, 0 < φ z := by
      intro z hz
      have h0 : 0 ≤ ∑ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      refine lt_of_le_of_ne (add_nonneg (norm_nonneg _) h0) fun h => ?_
      have h1 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) h0).mp h.symm
      have h2 : z.2 = S c := sub_eq_zero.mp (norm_eq_zero.mp h1.1)
      have h3 : ∀ j ∈ D c, z.1 j = (c : MarkedPoint m).1 j := fun j hj =>
        sub_eq_zero.mp (norm_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp h1.2 j hj))
      have h4 := huniq c z hz.1 h2 h3
      have h5 : ε c ≤ dist z (c : MarkedPoint m) := hz.2
      rw [h4, dist_self] at h5
      linarith [hε c]
    obtain ⟨a, ha, hmin⟩ : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ F, a ≤ φ z := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨z₀, hz₀, hmin⟩ := hFc.exists_isMinOn h hφ.continuousOn
      exact ⟨φ z₀, hφpos z₀ hz₀, fun z hz => hmin hz⟩
    have hn : (0 : ℝ) < (D c).card + 2 := by positivity
    refine ⟨a / ((D c).card + 2), div_pos ha hn, fun z hz h2 h1 => ?_⟩
    by_contra h
    have h3 := hmin z ⟨hz, not_lt.mp h⟩
    have h4 : ∑ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤
        (D c).card * (a / ((D c).card + 2)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ h1
    have h5 : ((D c).card : ℝ) * (a / ((D c).card + 2)) + a / ((D c).card + 2) < a := by
      have h6 : ((D c).card : ℝ) * (a / ((D c).card + 2)) + a / ((D c).card + 2) =
          a * (((D c).card + 1) / ((D c).card + 2)) := by ring
      rw [h6]
      exact mul_lt_of_lt_one_right ha ((div_lt_one hn).mpr (by linarith))
    exact absurd h3 (not_le.mpr ((add_le_add h2 h4).trans_lt (by linarith)))
  choose ρ hρ hρsep using hsep
  -- the cutoffs
  let a (c : C) : ℝ := min (ρ c) (d / (4 * G))
  have ha (c : C) : 0 < a c := lt_min (hρ c) (by positivity)
  let β (c : C) : ContDiffBump (0 : Point) := ⟨a c / 2, a c, half_pos (ha c), half_lt_self (ha c)⟩
  let τ (c : C) : ContDiffBump (S c) := ⟨a c / 2, a c, half_pos (ha c), half_lt_self (ha c)⟩
  let κ (c : C) (z : MarkedPoint m) : ℝ :=
    (∏ j ∈ D c, β c (z.1 j - (c : MarkedPoint m).1 j)) * τ c z.2
  have hκs (c : C) : ContDiff ℝ ∞ (κ c) := by
    refine ContDiff.mul (contDiff_prod fun j _ => ?_) ((τ c).contDiff.comp contDiff_snd)
    exact (β c).contDiff.comp (((contDiff_apply ℝ Point j).comp contDiff_fst).sub contDiff_const)
  have hκt (c : C) : ∀ z ∈ tsupport (κ c),
      (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c) ∧ ‖z.2 - S c‖ ≤ a c := by
    have hcl : IsClosed {z : MarkedPoint m |
        (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c) ∧ ‖z.2 - S c‖ ≤ a c} := by
      refine IsClosed.and ?_ (isClosed_le (by fun_prop) continuous_const)
      have h : {z : MarkedPoint m | ∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c} =
          ⋂ j ∈ D c, {z : MarkedPoint m | ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c} := by
        ext z
        simp
      rw [h]
      exact isClosed_biInter fun j _ => isClosed_le
        ((((continuous_apply j).comp continuous_fst).sub continuous_const).norm) continuous_const
    refine closure_minimal (fun z hz => ?_) hcl
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    refine ⟨fun j hj => ?_, ?_⟩
    · have h3 := Finset.prod_ne_zero_iff.mp h1 j hj
      have h4 : z.1 j - (c : MarkedPoint m).1 j ∈ Function.support (β c) := h3
      rw [(β c).support_eq, mem_ball_zero_iff] at h4
      exact h4.le
    · have h4 : z.2 ∈ Function.support (τ c) := h2
      rw [(τ c).support_eq, Metric.mem_ball, dist_eq_norm] at h4
      exact h4.le
  -- the finite subfamily
  let O (c : C) : Set (MarkedPoint m) :=
    {z | ‖z.2 - S c‖ < a c / 2 ∧ ∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ < a c / 2}
  have hO (c : C) : IsOpen (O c) := by
    have h : O c = {z | ‖z.2 - S c‖ < a c / 2} ∩
        ⋂ j ∈ D c, {z : MarkedPoint m | ‖z.1 j - (c : MarkedPoint m).1 j‖ < a c / 2} := by
      ext z
      simp [O]
    rw [h]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_biInter_finset fun j _ =>
      isOpen_lt ((((continuous_apply j).comp continuous_fst).sub continuous_const).norm)
        continuous_const)
  have hOself (c : C) : (c : MarkedPoint m) ∈ O c :=
    ⟨by simpa [hdel] using half_pos (ha c), fun j _ => by simpa using half_pos (ha c)⟩
  obtain ⟨F, hF⟩ := hCc.elim_finite_subcover O hO
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hOself ⟨z, hz⟩⟩)
  have hone (c : C) (z : MarkedPoint m) (hz : z ∈ O c) : κ c =ᶠ[𝓝 z] 1 := by
    filter_upwards [(hO c).mem_nhds hz] with w hw
    have h1 : ∀ j ∈ D c, β c (w.1 j - (c : MarkedPoint m).1 j) = 1 := fun j hj =>
      (β c).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hw.2 j hj).le)
    have h2 : τ c w.2 = 1 := (τ c).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hw.1.le)
    simp only [κ, Finset.prod_eq_one h1, h2, one_mul, Pi.one_apply]
  -- the glued function
  let Idx : Finset (Finset C) := F.powerset.erase ∅
  have hI (i : Idx) : (i : Finset C).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp i.2).1
  let c₀ (i : Idx) : C := (hI i).choose
  have hc₀ (i : Idx) : c₀ i ∈ (i : Finset C) := (hI i).choose_spec
  let Pn (i : Idx) (z : MarkedPoint m) : ℝ := ∏ c ∈ (i : Finset C), -κ c z
  let Φ (z : MarkedPoint m) : ℝ := ∑ i : Idx, -Pn i z * Ψ (c₀ i) z
  refine ⟨Φ, ContDiff.sum fun i _ => ((contDiff_prod fun c _ => (hκs c).neg).neg).mul (hΨs _),
    ?_, fun y hy s hs => ?_⟩
  · intro j x t b hb hx
    have hsmall {w : Point} (hw : ∃ k, |bary v k w| < d / 2) (c : C) (hj : j ∈ D c) :
        β c (w - (c : MarkedPoint m).1 j) = 0 := by
      obtain ⟨k, hk⟩ := hw
      refine (β c).zero_of_le_dist ?_
      rw [dist_zero_right]
      change a c ≤ _
      by_contra h
      rw [not_le] at h
      have h1 := hbary k w ((c : MarkedPoint m).1 j)
      have h2 : Deep v d ((c : MarkedPoint m).1 j) := (Finset.mem_filter.mp hj).2
      have h3 : G * ‖w - (c : MarkedPoint m).1 j‖ ≤ d / 4 := by
        rw [← hGd]
        exact mul_le_mul_of_nonneg_left (h.le.trans (min_le_right _ _)) hG0.le
      have h4 := (abs_le.mp (h1.trans h3)).1
      have h5 := (abs_lt.mp hk).2
      linarith [h2 k]
    have hκ (c : C) : κ c (update x j b, t) = κ c (x, t) := by
      refine congrArg (· * τ c t) (Finset.prod_congr rfl fun l hl => ?_)
      rcases eq_or_ne l j with rfl | hlj
      · simp only [update_self]
        rw [hsmall hb c hl, hsmall hx c hl]
      · simp only [update_of_ne hlj]
    have hdd : d / 2 ≤ d₀ := by
      have h : d ≤ d₀ := min_le_right _ _
      linarith
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (hΨi (c₀ i)).mono hdd j x t b hb hx
    simp only [Pn, hκ, h1]
  set z : MarkedPoint m := (fun j => y (markTime s j), s) with hz
  have hzC : z ∈ C := ⟨(y, s), ⟨hy, hs⟩, rfl⟩
  obtain ⟨c, hcF, hzc⟩ := mem_iUnion₂.mp (hF hzC)
  -- in every term either the cutoffs vanish or the local form is the weight
  have hterm : ∀ i : Idx, ∀ᶠ w in 𝓝 z, -Pn i w * Ψ (c₀ i) w = -Pn i w * R w := by
    intro i
    by_cases h : z ∈ tsupport (κ (c₀ i))
    swap
    · have h1 := notMem_tsupport_iff_eventuallyEq.mp h
      filter_upwards [h1] with w hw
      have h2 : Pn i w = 0 := Finset.prod_eq_zero (hc₀ i) (by rw [hw]; simp)
      rw [h2, neg_zero, zero_mul, zero_mul]
    have h1 := hκt (c₀ i) z h
    have h2 := hρsep (c₀ i) z hzC (h1.2.trans (min_le_left _ _))
      fun j hj => (h1.1 j hj).trans (min_le_left _ _)
    filter_upwards [hεR (c₀ i) z h2] with w hw
    rw [hw]
  filter_upwards [eventually_all.mpr hterm, hone c z hzc] with w hw hw1
  have h1 : Φ w = (∑ i : Idx, -Pn i w) * R w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hw i
  have h2 : ∑ i : Idx, -Pn i w = -∑ t ∈ Idx, ∏ c ∈ t, -κ c w := by
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_coe_sort Idx fun t => ∏ c ∈ t, -κ c w)
  have h3 : ∏ c ∈ F, (1 + -κ c w) = 0 :=
    Finset.prod_eq_zero hcF (by rw [hw1]; simp)
  rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset F),
    Finset.prod_empty] at h3
  have h4 : ∑ t ∈ Idx, ∏ c ∈ t, -κ c w = -1 := by
    change ∑ t ∈ F.powerset.erase ∅, ∏ c ∈ t, -κ c w = -1
    linarith
  rw [h1, h2, h4, neg_neg, one_mul]

end HearingTetrahedra.Wave.RowEvaluation
