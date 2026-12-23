import HearingTetrahedra.Wave.OrbitCover.StraightArcGlue
import HearingTetrahedra.Wave.OrbitCover.OpticalEndChart
import HearingTetrahedra.Wave.RowEvaluation.OpticalSectionStatements
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A straight band from local straight charts

An arc of periodic rays which near every parameter is, after continuous time shifts, a family of
parallel translates has, after time shifts and a change of parameter to the transverse
arclength, the local form of a straight band. No unfolding of the whole band is used.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {x : ℝ → Path} {r : ℝ} {p : ℝ} {θ σ : ℝ → ℝ}

/-- A straight chart of the arc `x` around the parameter `p`: the time shifts `θ` and the
transverse coordinate `σ`. Around every interior time of a member, up to countably many times, the
nearby shifted members are translates of it along a unit vector normal to its direction. -/
structure StraightChart (v : Fin 4 → Point) (x : ℝ → Path) (p r : ℝ) (θ σ : ℝ → ℝ) : Prop where
  /-- The time shifts are continuous. -/
  phase : ContinuousOn θ (arcPiece p r)
  /-- The transverse coordinate is continuous. -/
  continuous : ContinuousOn σ (arcPiece p r)
  /-- The transverse coordinate increases. -/
  mono : StrictMonoOn σ (arcPiece p r)
  /-- The members are locally parallel translates. -/
  straight : ∃ E : ℝ → Set ℝ, (∀ q, (E q).Countable) ∧
    ∀ q ∈ arcPiece p r, ∀ t₀ : ℝ, x q (t₀ + θ q) ∈ tetrahedronInterior v → t₀ + θ q ∉ E q →
    ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
      (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), x q (t + θ q) = x q (t₀ + θ q) + (t - t₀) • d) ∧
      ∀ q' ∈ arcPiece p r, |q' - q| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
        x q' (t + θ q') = x q (t + θ q) + (σ q' - σ q) • n ∧
          x q' (t + θ q') ∈ tetrahedronInterior v

/-- A path which meets the interior does so also off any countable set of times. -/
theorem exists_inside_off {y : Path} {E : Set ℝ} (hE : E.Countable)
    (inside : ∃ t : ℝ, y t ∈ tetrahedronInterior v) :
    ∃ t : ℝ, y t ∈ tetrahedronInterior v ∧ t ∉ E := by
  obtain ⟨t, ht⟩ := inside
  have op : IsOpen (y ⁻¹' (tetrahedronInterior v : Set Point)) :=
    (tetrahedronInterior v).isOpen.preimage y.continuous
  obtain ⟨u, hu, hE'⟩ := (hE.dense_compl ℝ).inter_open_nonempty _ op ⟨t, ht⟩
  exact ⟨u, hu, hE'⟩

/-- **Rigidity.** Two straight charts differ by constants near every common parameter. -/
theorem StraightChart.rigid {p' r' q : ℝ} {θ' σ' : ℝ → ℝ} (h : StraightChart v x p r θ σ)
    (h' : StraightChart v x p' r' θ' σ') (hq : q ∈ arcPiece p r ∩ arcPiece p' r')
    (inside : ∃ t : ℝ, x q t ∈ tetrahedronInterior v) :
    ∀ᶠ q' in 𝓝[arcPiece p r ∩ arcPiece p' r'] q,
      θ q' - θ' q' = θ q - θ' q ∧ σ q' - σ' q' = σ q - σ' q := by
  obtain ⟨E, hE, straight⟩ := h.straight
  obtain ⟨E', hE', straight'⟩ := h'.straight
  obtain ⟨t, ht, htE⟩ := exists_inside_off ((hE q).union (hE' q)) inside
  set t₀ := t - θ q with ht₀
  set t₁ := t - θ' q with ht₁
  have e0 : t₀ + θ q = t := sub_add_cancel _ _
  have e1 : t₁ + θ' q = t := sub_add_cancel _ _
  obtain ⟨n, d, τ, δ, hn, hd, hnd, hτ, hδ, line, move⟩ :=
    straight q hq.1 t₀ (by rwa [e0]) (by rw [e0]; exact fun c => htE (Or.inl c))
  obtain ⟨n', d', τ', δ', hn', -, hnd', hτ', hδ', line', move'⟩ :=
    straight' q hq.2 t₁ (by rwa [e1]) (by rw [e1]; exact fun c => htE (Or.inr c))
  have same : d' = d := by
    set a := min τ τ' with ha
    have ha0 : 0 < a := lt_min hτ hτ'
    have h1 := line (t₀ + a) ⟨by linarith, by linarith [min_le_left τ τ']⟩
    have h2 := line' (t₁ + a) ⟨by linarith, by linarith [min_le_right τ τ']⟩
    have h3 : t₁ + a + θ' q = t₀ + a + θ q := by linarith
    rw [h3, h1, e0, e1, add_sub_cancel_left, add_sub_cancel_left] at h2
    exact (smul_right_injective Point ha0.ne' (add_left_cancel h2)).symm
  subst d'
  have psi : ContinuousWithinAt (fun q' => θ q' - θ' q') (arcPiece p r ∩ arcPiece p' r') q :=
    ((h.phase q hq.1).mono inter_subset_left).sub ((h'.phase q hq.2).mono inter_subset_right)
  have small : ∀ᶠ q' in 𝓝[arcPiece p r ∩ arcPiece p' r'] q,
      |(θ' q' - θ' q) - (θ q' - θ q)| < τ := by
    filter_upwards [psi (ball_mem_nhds _ hτ)] with q' hq'
    rw [mem_preimage, mem_ball, Real.dist_eq, abs_sub_comm] at hq'
    have e : (θ' q' - θ' q) - (θ q' - θ q) = (θ q - θ' q) - (θ q' - θ' q') := by ring
    rwa [e]
  have close : ∀ᶠ q' in 𝓝[arcPiece p r ∩ arcPiece p' r'] q, dist q' q < min δ δ' :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q (lt_min hδ hδ'))
  filter_upwards [small, close, self_mem_nhdsWithin] with q' hsmall hdist hq'
  rw [Real.dist_eq] at hdist
  set a := (θ' q' - θ' q) - (θ q' - θ q) with ha
  rw [abs_lt] at hsmall
  have ta : t₀ + a ∈ Icc (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
  have m1 := (move q' hq'.1 (hdist.le.trans (min_le_left _ _)) (t₀ + a) ta).1
  have m2 := (move' q' hq'.2 (hdist.le.trans (min_le_right _ _)) t₁
    ⟨by linarith, by linarith⟩).1
  have shift : t₀ + a + θ q' = t₁ + θ' q' := by rw [ha]; linarith
  rw [shift, m2, line (t₀ + a) ta, e1, e0, add_sub_cancel_left, add_assoc] at m1
  have key : (σ' q' - σ' q) • n' = a • d + (σ q' - σ q) • n := add_left_cancel m1
  have a0 : a = 0 := by
    have h1 := congrArg (fun w => ⟪w, d⟫) key
    simp only [inner_add_left, real_inner_smul_left] at h1
    rw [hnd, hnd', real_inner_self_eq_norm_sq, hd] at h1
    linarith
  rw [a0, zero_smul, zero_add] at key
  have size : |σ' q' - σ' q| = |σ q' - σ q| := by
    have h1 := congrArg norm key
    rwa [norm_smul, norm_smul, hn, hn', mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
  have diff : σ q' - σ q = σ' q' - σ' q := by
    rcases lt_trichotomy q' q with hc | hc | hc
    · have s1 := h.mono hq'.1 hq.1 hc
      have s2 := h'.mono hq'.2 hq.2 hc
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at size
      linarith
    · rw [hc, sub_self, sub_self]
    · have s1 := h.mono hq.1 hq'.1 hc
      have s2 := h'.mono hq.2 hq'.2 hc
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at size
      linarith
  exact ⟨by linarith, by linarith⟩

/-- **The straight band of an arc with local straight charts.** The new members are time shifts of
the old ones, and the parameter is the transverse arclength. -/
theorem exists_straightBand_of_charts (hx : ContinuousOn x (Icc 0 1))
    (inside : ∀ q ∈ Icc (0 : ℝ) 1, ∃ t : ℝ, x q t ∈ tetrahedronInterior v)
    (charts : ∀ p ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∃ θ σ : ℝ → ℝ, StraightChart v x p r θ σ) :
    ∃ (width : ℝ) (z : ℝ → Path) (g θ : ℝ → ℝ), StraightBand v z width ∧
      ContinuousOn z (Icc 0 width) ∧ BijOn g (Icc 0 width) (Icc 0 1) ∧
      (∀ s ∈ Icc 0 width, z s = timeShift (x (g s)) (θ s)) ∧
      ∀ s₀ ∈ Icc 0 width, ∃ E : Set ℝ, E.Countable ∧
        ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v → t₀ ∉ E →
          ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
            (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), z s₀ t = z s₀ t₀ + (t - t₀) • d) ∧
            ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
              z s t = z s₀ t + (s - s₀) • n := by
  choose! r hr θ σ hc using charts
  let f : ℝ → ℝ → ℝ × ℝ := fun p q => (θ p q, σ p q)
  obtain ⟨F, hF⟩ := exists_glued_coordinate (f := f) hr (fun p hp p' hp' q hq => by
    filter_upwards [(hc p hp).rigid (hc p' hp') hq (inside q hq.1.2)] with q' hq'
    exact Prod.ext hq'.1 hq'.2)
  set Θ : ℝ → ℝ := fun q => (F q).1 with hΘ
  set S : ℝ → ℝ := fun q => (F q).2 with hS
  -- the glued coordinates are locally a chart plus constants
  have loc : ∀ q ∈ Icc (0 : ℝ) 1, ∃ p ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, ∃ ε > 0,
      ∀ q' ∈ Icc (0 : ℝ) 1, dist q' q < ε →
        q' ∈ arcPiece p (r p) ∧ Θ q' = θ p q' + a ∧ S q' = σ p q' + b := by
    intro q hq
    obtain ⟨p, hp, c, hev⟩ := hF q hq
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨p, hp, c.1, c.2, ε, hε, fun q' hq' hd => ?_⟩
    obtain ⟨h1, h2⟩ := hsub ⟨hd, hq'⟩
    exact ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have cont : ContinuousOn Θ (Icc 0 1) ∧ ContinuousOn S (Icc 0 1) := by
    have key : ∀ (G : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (q p c ε : ℝ), q ∈ Icc (0 : ℝ) 1 → 0 < ε →
        ContinuousOn (g p) (arcPiece p (r p)) →
        (∀ q' ∈ Icc (0 : ℝ) 1, dist q' q < ε → q' ∈ arcPiece p (r p) ∧ G q' = g p q' + c) →
        ContinuousWithinAt G (Icc 0 1) q := by
      intro G g q p c ε hq hε hg h
      have ev : ∀ᶠ q' in 𝓝[Icc 0 1] q, q' ∈ arcPiece p (r p) ∧ G q' = g p q' + c := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hε),
          self_mem_nhdsWithin] with q' h1 h2
        exact h q' h2 h1
      have self := h q hq (by rwa [dist_self])
      have le : 𝓝[Icc 0 1] q ≤ 𝓝[arcPiece p (r p)] q :=
        le_inf inf_le_left (le_principal_iff.mpr (ev.mono fun _ h => h.1))
      have lim := ((hg q self.1).mono_left le).add_const c
      rw [← self.2] at lim
      exact lim.congr' (ev.mono fun _ h => h.2.symm)
    constructor <;> intro q hq <;> obtain ⟨p, hp, a, b, ε, hε, h⟩ := loc q hq
    · exact key Θ θ q p a ε hq hε (hc p hp).phase fun q' h1 h2 =>
        ⟨(h q' h1 h2).1, (h q' h1 h2).2.1⟩
    · exact key S σ q p b ε hq hε (hc p hp).continuous fun q' h1 h2 =>
        ⟨(h q' h1 h2).1, (h q' h1 h2).2.2⟩
  obtain ⟨contΘ, contS⟩ := cont
  have mono : StrictMonoOn S (Icc 0 1) := by
    have right : ∀ a ∈ Ico (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] a, S a < S b := by
      intro a ha
      obtain ⟨p, hp, c1, c2, ε, hε, h⟩ := loc a (Ico_subset_Icc_self ha)
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha.2 (lt_add_of_pos_right a hε))] with b hb
      have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hb.1.le, hb.2.le.trans (min_le_left _ _)⟩
      have hbd : dist b a < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb.1), sub_lt_iff_lt_add']
        exact hb.2.trans_le (min_le_right _ _)
      obtain ⟨a1, -, a3⟩ := h a (Ico_subset_Icc_self ha) (by rwa [dist_self])
      obtain ⟨b1, -, b3⟩ := h b hb1 hbd
      rw [a3, b3]
      exact add_lt_add_left ((hc p hp).mono a1 b1 hb.1) c2
    intro a ha b hb hab
    have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    have inj : InjOn S (Icc a b) := by
      have no : ∀ c ∈ Icc a b, ∀ e ∈ Icc a b, c < e → S c ≠ S e := by
        intro c hce e he hlt heq
        -- a maximum of `S` inside `[c, e]` would contradict the local increase
        obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
          (contS.mono ((Icc_subset_Icc hce.1 he.2).trans sub))
        have inner : ∀ m' ∈ Ico c e, IsMaxOn S (Icc c e) m' → False := by
          intro m' hm' hmax'
          have h0 : m' ∈ Ico (0 : ℝ) 1 :=
            ⟨(sub hce).1.trans hm'.1, hm'.2.trans_le (sub he).2⟩
          obtain ⟨w, hw1, hw2⟩ := ((right m' h0).and (Ioo_mem_nhdsGT hm'.2)).exists
          exact absurd (hmax' ⟨hm'.1.trans hw2.1.le, hw2.2.le⟩) (not_le.mpr hw1)
        rcases hm.2.lt_or_eq with h | h
        · exact inner m ⟨hm.1, h⟩ hmax
        · refine inner c ⟨le_rfl, hlt⟩ fun w hw => ?_
          exact (hmax hw).trans_eq (h ▸ heq.symm)
      intro c hc' e he heq
      rcases lt_trichotomy c e with h | h | h
      · exact absurd heq (no c hc' e he h)
      · exact h
      · exact absurd heq.symm (no e he c hc' h)
    have h0 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, hab.trans_le hb.2⟩
    obtain ⟨w, hw1, hw2⟩ := ((right a h0).and (Ioo_mem_nhdsGT hab)).exists
    rcases (contS.mono sub).strictMonoOn_of_injOn_Icc' hab.le inj with h | h
    · exact h (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    · exact absurd (h (left_mem_Icc.mpr hab.le) ⟨hw2.1.le, hw2.2.le⟩ hw2.1) (not_lt.mpr hw1.le)
  -- the parameter is the transverse arclength
  set width := S 1 - S 0 with hwidth
  have width_pos : 0 < width :=
    sub_pos.mpr (mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) one_pos)
  set T : ℝ → ℝ := fun q => S q - S 0 with hT
  have Tmono : StrictMonoOn T (Icc 0 1) := fun a ha b hb h => sub_lt_sub_right (mono ha hb h) _
  have Tcont : ContinuousOn T (Icc 0 1) := contS.sub continuousOn_const
  have image : T '' Icc 0 1 = Icc 0 width := by
    refine (Tcont.image_Icc_of_monotoneOn zero_le_one Tmono.monotoneOn).trans ?_
    simp only [hT, sub_self, hwidth]
  have bij : BijOn T (Icc 0 1) (Icc 0 width) := image ▸ Tmono.injOn.bijOn_image
  set g := Function.invFunOn T (Icc 0 1) with hg
  have inv : InvOn g T (Icc 0 1) (Icc 0 width) := bij.invOn_invFunOn
  have gbij : BijOn g (Icc 0 width) (Icc 0 1) := bij.symm inv.symm
  have gcont : ContinuousOn g (Icc 0 width) := by
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : Icc (0 : ℝ) 1 ≃ Icc 0 width := bij.equiv T
    have he : Continuous e := (continuousOn_iff_continuous_domRestrict.mp Tcont).subtype_mk _
    have hs := he.continuous_symm_of_equiv_compact_to_t2
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp hs).congr fun s => ?_
    have h1 : T (e.symm s : ℝ) = s := congrArg Subtype.val (e.apply_symm_apply s)
    change (e.symm s : ℝ) = g s
    rw [← h1]
    exact (inv.1 (e.symm s).2).symm
  set z : ℝ → Path := fun s => timeShift (x (g s)) (Θ (g s)) with hz
  have zcont : ContinuousOn z (Icc 0 width) := by
    have h1 : ContinuousOn (fun s => (x (g s), Θ (g s))) (Icc 0 width) :=
      (hx.comp gcont gbij.mapsTo).prodMk (contΘ.comp gcont gbij.mapsTo)
    exact continuous_timeShift_pair.comp_continuousOn h1
  have zapp (s t : ℝ) : z s t = x (g s) (t + Θ (g s)) := rfl
  have full : ∀ s₀ ∈ Icc 0 width, ∃ E : Set ℝ, E.Countable ∧
      ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v → t₀ ∉ E →
        ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
          (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), z s₀ t = z s₀ t₀ + (t - t₀) • d) ∧
          ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
            z s t = z s₀ t + (s - s₀) • n := by
    intro s₀ hs₀
    set q := g s₀ with hq
    have hq1 : q ∈ Icc (0 : ℝ) 1 := gbij.mapsTo hs₀
    obtain ⟨p, hp, a, b, ε, hε, h⟩ := loc q hq1
    obtain ⟨qa, qΘ, qS⟩ := h q hq1 (by rwa [dist_self])
    obtain ⟨E, hE, straight⟩ := (hc p hp).straight
    refine ⟨(fun u => u - (θ p q + a)) '' E q, (hE q).image _, fun t₀ int off => ?_⟩
    have shift (t : ℝ) : z s₀ t = x q (t + a + θ p q) := by
      change x q (t + Θ q) = x q (t + a + θ p q)
      congr 1
      rw [qΘ]
      ring
    have off' : t₀ + a + θ p q ∉ E q := fun c => off ⟨_, c, by ring⟩
    obtain ⟨n, d, τ, δ, hn, hd, hnd, hτ, hδ, line, move⟩ :=
      straight q qa (t₀ + a) (by rwa [← shift]) off'
    have near : ∀ᶠ s in 𝓝[Icc 0 width] s₀, dist (g s) q < min ε δ :=
      (gcont s₀ hs₀) (ball_mem_nhds _ (lt_min hε hδ))
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp near
    have mem (t : ℝ) (ht : t ∈ Icc (t₀ - τ) (t₀ + τ)) :
        t + a ∈ Icc (t₀ + a - τ) (t₀ + a + τ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨n, d, τ, η / 2, hn, hd, hnd, hτ, half_pos hη, fun t ht => ?_,
      fun s hs hss t ht => ?_⟩
    · rw [shift, shift, line _ (mem t ht), add_sub_add_right_eq_sub]
    have hd' : dist (g s) q < min ε δ := hsub ⟨by
      rw [mem_ball, Real.dist_eq]
      linarith, hs⟩
    have hgs := gbij.mapsTo hs
    obtain ⟨ga, gΘ, gS⟩ := h (g s) hgs (hd'.trans_le (min_le_left _ _))
    have hδ' : |g s - q| ≤ δ := by
      rw [← Real.dist_eq]
      exact (hd'.trans_le (min_le_right _ _)).le
    have m1 := (move (g s) ga hδ' (t + a) (mem t ht)).1
    have coord : σ p (g s) - σ p q = s - s₀ := by
      have h1 : T (g s) = s := inv.2 hs
      have h2 : T q = s₀ := inv.2 hs₀
      simp only [hT] at h1 h2
      rw [gS] at h1
      rw [qS] at h2
      linarith
    have other : z s t = x (g s) (t + a + θ p (g s)) := by
      change x (g s) (t + Θ (g s)) = x (g s) (t + a + θ p (g s))
      congr 1
      rw [gΘ]
      ring
    rw [other, shift, ← coord]
    exact m1
  refine ⟨width, z, g, fun s => Θ (g s), ⟨width_pos, fun s₀ hs₀ => ?_⟩, zcont, gbij,
    fun s _ => rfl, full⟩
  set q := g s₀ with hq
  have hq1 : q ∈ Icc (0 : ℝ) 1 := gbij.mapsTo hs₀
  obtain ⟨p, hp, a, b, ε, hε, h⟩ := loc q hq1
  obtain ⟨qa, qΘ, qS⟩ := h q hq1 (by rwa [dist_self])
  obtain ⟨E, hE, straight⟩ := (hc p hp).straight
  obtain ⟨t, ht, htE⟩ := exists_inside_off (hE q) (inside q hq1)
  obtain ⟨n, d, τ, δ, hn, hd, hnd, hτ, hδ, line, move⟩ :=
    straight q qa (t - θ p q) (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
  set t₀ := t - θ p q - a with ht₀
  have near : ∀ᶠ s in 𝓝[Icc 0 width] s₀, dist (g s) q < min ε δ :=
    (gcont s₀ hs₀) (ball_mem_nhds _ (lt_min hε hδ))
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp near
  have eqn (s : ℝ) (hs : s ∈ Icc 0 width) (hd' : dist (g s) q < min ε δ) (u : ℝ)
      (hu : u ∈ Icc t₀ (t₀ + τ)) :
      z s u = z s₀ u + (s - s₀) • n ∧ z s u ∈ tetrahedronInterior v := by
    have hgs := gbij.mapsTo hs
    obtain ⟨ga, gΘ, gS⟩ := h (g s) hgs (hd'.trans_le (min_le_left _ _))
    have hua : u + a ∈ Icc (t - θ p q - τ) (t - θ p q + τ) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hδ' : |g s - q| ≤ δ := by
      rw [← Real.dist_eq]
      exact (hd'.trans_le (min_le_right _ _)).le
    obtain ⟨m1, m2⟩ := move (g s) ga hδ' (u + a) hua
    have e1 : u + Θ (g s) = u + a + θ p (g s) := by rw [gΘ]; ring
    have e2 : u + Θ q = u + a + θ p q := by rw [qΘ]; ring
    have coord : σ p (g s) - σ p q = s - s₀ := by
      have h1 : T (g s) = s := inv.2 hs
      have h2 : T q = s₀ := inv.2 hs₀
      simp only [hT] at h1 h2
      rw [gS] at h1
      rw [qS] at h2
      linarith
    rw [zapp, zapp, ← hq, e1, e2, ← coord]
    exact ⟨m1, m2⟩
  have self : dist (g s₀) q < min ε δ := by
    rw [← hq, dist_self]
    exact lt_min hε hδ
  refine ⟨n, t₀, τ, η / 2, hn, hτ, half_pos hη, ?_, fun s hs hss u hu => ?_⟩
  · have e (u : ℝ) (hu : u ∈ Icc t₀ (t₀ + τ)) :
        z s₀ u = x q (t - θ p q + θ p q) + (u + a - (t - θ p q)) • d := by
      have hua : u + a ∈ Icc (t - θ p q - τ) (t - θ p q + τ) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have e2 : u + Θ q = u + a + θ p q := by rw [qΘ]; ring
      rw [zapp, ← hq, e2]
      exact line _ hua
    rw [e _ (right_mem_Icc.mpr (le_add_of_nonneg_right hτ.le)),
      e _ (left_mem_Icc.mpr (le_add_of_nonneg_right hτ.le)), add_sub_add_left_eq_sub,
      ← sub_smul, real_inner_smul_right, hnd, mul_zero]
  · refine eqn s hs (hsub ⟨?_, hs⟩) u hu
    rw [mem_ball, Real.dist_eq]
    linarith

end HearingTetrahedra.Wave.OrbitCover
