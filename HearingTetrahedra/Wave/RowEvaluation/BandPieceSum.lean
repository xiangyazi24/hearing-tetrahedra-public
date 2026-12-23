import HearingTetrahedra.Wave.RowEvaluation.BandPieceGerm
import HearingTetrahedra.Wave.RowEvaluation.BandStripAverage

/-!
# The weights of a band from its pieces

The trace of every piece of the band is, up to rapid decay, minus one free chain that closes with
the glide of its direction. The weights of these chains, summed over the pieces and over the
powers of the glide, are near the lines of the strip the large weight in frames along the members.
If the large weight is there the law of the delays times one minus the end sections, then the
chains of each direction are the weights of a band.
-/

noncomputable section

open Filter Function MeasureTheory Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {ι : Type*} {L width σ : ℝ} {z : ι → ℝ → Path}
  {Φ : MarkedPoint m → ℝ} {η δ d₀ ρ : ℝ} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
  {G : Point ≃ᵃⁱ[ℝ] Point}

/-- In the chain with one motion the unfolding is trivial. -/
theorem unfoldMotion_closedMotions (m : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) (j : Fin (m + 1)) :
    unfoldMotion (closedMotions m G) j = AffineIsometryEquiv.refl ℝ Point := by
  induction j using Fin.induction with
  | zero => exact unfoldMotion_zero _
  | succ j ih =>
    rw [unfoldMotion_succ, ih, closedMotions_castSucc]
    rfl

/-- The chain with one motion closes with this motion. -/
theorem closingMotion_closedMotions (m : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) :
    closingMotion (closedMotions m G) = G := by
  rw [closingMotion, unfoldMotion_closedMotions, closedMotions_last]
  rfl

/-- In the chain with one motion the unfolded weight is the weight. -/
theorem unfoldWeight_closedMotions (m : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ) :
    unfoldWeight (closedMotions m G) w = w := by
  funext ζ
  simp only [unfoldWeight, unfoldMotion_closedMotions]
  rfl

/-- The average does not see an average over the reflection of the normal coordinate. -/
theorem bandAverage_mirrorAverage (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point)
    (W : MarkedPoint m → ℂ) : bandAverage E p (mirrorAverage E p 2 W) = bandAverage E p W := by
  have h : mirrorAverage E p 2 (mirrorAverage E p 2 W) = mirrorAverage E p 2 W := by
    funext ζ
    simp only [mirrorAverage, bandMirror_bandMirror]
    ring
  funext ζ
  rw [bandAverage, bandAverage, h]

/-- The reflection of the normal coordinate fixes the points of the strip. -/
theorem bandMirror_stripPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (S Y : ℝ) :
    bandMirror E p 2 (stripPoint E p S Y) = stripPoint E p S Y := by
  rw [bandMirror, stripPoint, add_assoc, add_sub_cancel_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, E.inner_eq_ite, E.inner_eq_ite,
    if_neg (by decide), if_neg (by decide)]
  simp

/-- The weight of the end sections does not depend on the normal coordinate. -/
theorem IsGlide.stripWeight_mirror (h : IsGlide G E p L) {A : Type*} [Fintype A]
    (X : A → StripEnd width) (x : Fin (m + 1) → Point) :
    stripWeight X G E p L (fun j => bandMirror E p 2 (x j)) = stripWeight X G E p L x := by
  have hm := h.apply_mirror (i := 2) (by decide) (σ := -1) (by norm_num)
    (by rw [h.normal, neg_one_smul])
  simp only [stripWeight, closedMotions_mirror hm, inner_bandMirror]
  simp

/-- The tuple on a line of the strip. -/
def stripTuple (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (S Y : ℝ)
    (t : Fin (m + 1) → ℝ) : MarkedPoint m := (fun j => stripPoint E p (S + markTime t j) Y, t)

variable {P : RemainderPiece v m (bandCore width σ z) Φ η δ d₀}

/-- **The developed piece.** The trace of a piece is, up to rapid decay, minus a free chain that
closes with the glide, and the weight of this chain is known near the lines of the strip. -/
theorem PieceCenter.exists_developed (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u)) (C : PieceCenter P ρ)
    (hG : IsGlide G E p L) :
    ∃ W : MarkedPoint m → ℂ, JointTest W ∧ (∀ ζ ∈ tsupport W, 0 < ∑ j, ζ.2 j) ∧
      (RapidDecay fun k => chainTrace (fun j => placedGap (P.H j) (P.e j))
        (fun ζ => ((P.u ζ : ℝ) : ℂ)) k + freeChain (closedMotions m G) W k) ∧
      (∀ S, ∀ Y ∈ Ioo 0 width, ∀ t : Fin (m + 1) → ℝ, ∑ j, t j = L → ∀ d' M' H,
        MemberFrames v E p S Y t (timeShift (z C.i Y) S)
          (fun β => timeShift (z C.i (Y + β)) S) d' M' H →
        ∃ b : Bool, ∀ᶠ ζ' in 𝓝 (stripTuple E p S Y t), ∀ᶠ N : ℕ in atTop,
          ∑ r ∈ translateBlock N, W (glideTuple G r ζ') =
            ((P.u (fun j => H j (flipPoint E p b (ζ'.1 j)), ζ'.2) : ℝ) : ℂ)) ∧
      ∀ S Y, ∀ t : Fin (m + 1) → ℝ, ∑ j, t j = L →
        (Y ∉ Icc σ (width - σ) ∨ ((fun j => timeShift (z C.i Y) S (markTime t j), t) :
          MarkedPoint m) ∉ tsupport P.u) →
        ∀ᶠ ζ' in 𝓝 (stripTuple E p S Y t), ∀ r : ℤ, W (glideTuple G r ζ') = 0 := by
  rcases C.exists_chain hv hσ hz hB hη hΦ with ⟨hno, h⟩ | ⟨ζ, s, φ, d, M, hray, -, h⟩
  · refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, fun ζ hζ => ?_, ?_, ?_,
      fun _ _ _ _ _ => Eventually.of_forall fun _ _ => rfl⟩
    · simp [tsupport] at hζ
    · have h1 := freeChain_const_mul (closedMotions m G) 0 fun _ : MarkedPoint m => (0 : ℂ)
      simp only [zero_mul] at h1
      simpa only [h1, add_zero] using h
    · intro S Y hY t hL d' M' H hH
      refine ⟨false, ?_⟩
      have h1 : ((fun j => H j (stripPoint E p (S + markTime t j) Y), t) : MarkedPoint m) ∉
          tsupport P.u := by
        intro h2
        simp only [(hH.frame _).1] at h2
        refine hno _ h2 (timeShift (z C.i Y) S) ?_ fun j => rfl
        rw [hL]
        exact periodicRay_shiftPath (hz.rays_mem C.i Y ⟨hY.1.le, hY.2.le⟩) S
      have h2 := ((continuous_moveMarks H).tendsto (stripTuple E p S Y t)).eventually
        (notMem_tsupport_iff_eventuallyEq.mp h1)
      filter_upwards [h2] with ζ' h3
      refine Eventually.of_forall fun N => ?_
      simp only [flipPoint, Bool.false_eq_true, if_false, Finset.sum_const_zero]
      rw [h3]
      simp
  · obtain ⟨n, F, hF⟩ := hray.exists_develops hv hσ hz hB hη hG
    have hcont := continuous_moveMarks F
    refine ⟨fun ζ' => ((P.u (fun j => F j (ζ'.1 j), ζ'.2) : ℝ) : ℂ),
      jointTest_move P.jointTest F, fun ζ' hζ' => ?_, ?_, ?_, ?_⟩
    · have h1 : tsupport (fun ζ' : MarkedPoint m =>
          ((P.u (fun j => F j (ζ'.1 j), ζ'.2) : ℝ) : ℂ)) ⊆
            (fun ζ' : MarkedPoint m => ((fun j => F j (ζ'.1 j), ζ'.2) : MarkedPoint m)) ⁻¹'
              tsupport P.u := by
        refine closure_minimal (fun ζ₁ h2 => subset_tsupport _ fun h3 => h2 ?_)
          ((isClosed_tsupport _).preimage hcont)
        beta_reduce
        rw [h3, Complex.ofReal_zero]
      exact Finset.sum_pos (fun j _ => (P.delay_mem _ (h1 hζ') j).1) Finset.univ_nonempty
    · refine (congrArg RapidDecay (funext fun k => ?_)).mp h
      rw [freeChain_move hF.chain]
    · intro S Y hY t hL d' M' H hH
      obtain ⟨b, hb⟩ := hF.exists_germ hv hσ hz hB hη hΦ hG hray hY hL hH
      refine ⟨b, ?_⟩
      filter_upwards [hb] with ζ' h1
      filter_upwards [h1] with N h2
      simp only [glideTuple]
      rw [← Complex.ofReal_sum, h2]
    · intro S Y t hL hor
      have h1 := C.eventually_zero hB hG F (A := univ) (ζ := stripTuple E p S Y t)
        fun r _ hmem => by
          have h2 := hF.exists_visit hv hσ hz hB hη hΦ hG hray hL r hmem
          rcases hor with h3 | h3
          · exact h3 h2.1
          · exact h3 h2.2
      filter_upwards [h1] with ζ' h2 r
      simp only [glideTuple]
      rw [h2 r (mem_univ r), Complex.ofReal_zero]

/-- **The weights of a band.** The pieces sum up to the large weight near the tuples of the core,
and in frames along the members the large weight is the law of the delays times one minus the end
sections of the direction. Then the traces of the pieces are, up to rapid decay, minus the free
chains of one family of band weights for each direction. -/
theorem exists_bandWeights [Fintype ι] [DecidableEq ι] (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hσ : 0 < σ) (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    {N : ℕ} (P : Fin N → RemainderPiece v m (bandCore width σ z) Φ η δ d₀)
    (hΦ : ∀ a, SeesBand v L δ (bandCore width σ z) (tsupport (P a).u))
    {Θ : (Fin (m + 1) → ℝ) → ℝ}
    (hΘ : ∀ i, ∀ Y ∈ Icc σ (width - σ), ∀ S, ∀ t, ∑ j, t j = L → t ∉ tsupport Θ →
      Φ =ᶠ[𝓝 ((fun j => timeShift (z i Y) S (markTime t j), t) : MarkedPoint m)] 0)
    (hpos : ∀ t ∈ tsupport Θ, ∀ j, 0 < t j)
    (hsum : ∀ i, ∀ Y ∈ Icc σ (width - σ), ∀ S, ∀ t ∈ tsupport Θ, ∑ j, t j = L →
      (fun ζ => ∑ a, (P a).u ζ) =ᶠ[𝓝 ((fun j => timeShift (z i Y) S (markTime t j), t) :
        MarkedPoint m)] Φ)
    {G : ι → Point ≃ᵃⁱ[ℝ] Point} {E : ι → OrthonormalBasis (Fin 3) ℝ Point} {p : ι → Point}
    (hG : ∀ i, IsGlide (G i) (E i) (p i) L) {A : ι → Type*} [∀ i, Fintype (A i)]
    (X : ∀ i, A i → StripEnd width)
    (hend : ∀ i, ∀ Y ∈ Icc 0 width, Y ∉ Icc σ (width - σ) → ∀ S, ∀ t ∈ tsupport Θ, ∑ j, t j = L →
      ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y t),
        stripWeight (X i) (G i) (E i) (p i) L ζ'.1 = 0)
    (hcore : ∀ i, ∀ Y ∈ Icc σ (width - σ), ∀ S, ∀ t ∈ tsupport Θ, ∑ j, t j = L → ∀ d' M' H,
      MemberFrames v (E i) (p i) S Y t (timeShift (z i Y) S)
          (fun β => timeShift (z i (Y + β)) S) d' M' H →
        ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y t), Φ (fun j => H j (ζ'.1 j), ζ'.2) =
          Θ ζ'.2 * stripWeight (X i) (G i) (E i) (p i) L ζ'.1) :
    ∃ u : ι → Fin N → MarkedPoint m → ℂ,
      (∀ i, BandWeights (fun _ => closedMotions m (G i)) (u i) (G i) (E i) (p i) L Θ
        ((L * (width - ∑ α, (X i α).mass) : ℝ) : ℂ)) ∧
      RapidDecay fun k => ∑ a, chainTrace (fun j => placedGap ((P a).H j) ((P a).e j))
          (fun ζ => (((P a).u ζ : ℝ) : ℂ)) k +
        ∑ i, ∑ a, freeChain (closedMotions m (G i)) (u i a) k := by
  have hC (a) : Nonempty (PieceCenter (P a) ρ) := exists_pieceCenter hσ.le hB (P a)
  let C (a) : PieceCenter (P a) ρ := (hC a).some
  choose W hW hWpos hWdecay hWgerm hWzero using fun a =>
    (C a).exists_developed hv hσ hz hB hη (hΦ a) (hG (C a).i)
  let u (i : ι) (a : Fin N) : MarkedPoint m → ℂ := if (C a).i = i then W a else fun _ => 0
  have hu (i a) : JointTest (u i a) := by
    by_cases h : (C a).i = i
    · simpa only [u, if_pos h] using hW a
    · simp only [u, if_neg h]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
  refine ⟨u, fun i => ⟨hu i, fun a ζ hζ => ?_, fun _ => closingMotion_closedMotions m _, hG i, ?_⟩,
    ?_⟩
  · by_cases h : (C a).i = i
    · simp only [u, if_pos h] at hζ
      exact hWpos a ζ hζ
    · simp only [u, if_neg h] at hζ
      simp [tsupport] at hζ
  · intro ζ hζ hζL
    simp only [unfoldWeight_closedMotions]
    let W₀ : MarkedPoint m → ℂ := fun ζ' => ∑ a, u i a ζ'
    have hW₀ : JointTest W₀ := jointTest_sum _ fun a _ => hu i a
    have hmc : Continuous fun ζ' : MarkedPoint m =>
        ((fun j => bandMirror (E i) (p i) 2 (ζ'.1 j), ζ'.2) : MarkedPoint m) := by
      have := continuous_bandMirror (E i) (p i) 2
      fun_prop
    have hmfix (S Y) : ((fun j => bandMirror (E i) (p i) 2
        ((stripTuple (E i) (p i) S Y ζ.2).1 j), (stripTuple (E i) (p i) S Y ζ.2).2) :
          MarkedPoint m) = stripTuple (E i) (p i) S Y ζ.2 := by
      simp only [stripTuple, bandMirror_stripPoint]
    have hpt (V : ℝ × ℝ) : ((shiftTuple (E i) ζ.1 V, ζ.2) : MarkedPoint m) =
        stripTuple (E i) (p i) V.1 V.2 ζ.2 := by
      refine Prod.ext (funext fun j => ?_) rfl
      simp only [shiftTuple, stripTuple, stripPoint, hζ, bandShift]
      module
    -- the mirror average commutes with the powers of the glide
    have hav (r : ℤ) (ζ' : MarkedPoint m) :
        mirrorAverage (E i) (p i) 2 W₀ (glideTuple (G i) r ζ') = (1 / 2 : ℂ) *
          (W₀ (glideTuple (G i) r ζ') + W₀ (glideTuple (G i) r
            (fun j => bandMirror (E i) (p i) 2 (ζ'.1 j), ζ'.2))) := by
      simp only [mirrorAverage, glideTuple, (hG i).zpow_mirror]
    have hzero (S Y) (h : Y ∉ Icc σ (width - σ) ∨ ζ.2 ∉ tsupport Θ) :
        ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2), ∀ᶠ N : ℕ in atTop,
          ∑ r ∈ translateBlock N, mirrorAverage (E i) (p i) 2 W₀ (glideTuple (G i) r ζ') = 0 := by
      have h1 : ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2), ∀ r : ℤ,
          W₀ (glideTuple (G i) r ζ') = 0 := by
        have h2 (a) : ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2), ∀ r : ℤ,
            u i a (glideTuple (G i) r ζ') = 0 := by
          by_cases h3 : (C a).i = i
          · simp only [u, if_pos h3]
            have h4 := hWzero a S Y ζ.2 hζL (by
              by_cases h5 : Y ∈ Icc σ (width - σ)
              · exact Or.inr fun hx => (P a).not_zero hx
                  (hΘ _ Y h5 S ζ.2 hζL (h.resolve_left (not_not_intro h5)))
              · exact Or.inl h5)
            rwa [h3] at h4
          · simp only [u, if_neg h3]
            exact Eventually.of_forall fun _ _ => trivial
        filter_upwards [eventually_all.mpr h2] with ζ' h3 r
        exact Finset.sum_eq_zero fun a _ => h3 a r
      have h2 : ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2), ∀ r : ℤ,
          W₀ (glideTuple (G i) r (fun j => bandMirror (E i) (p i) 2 (ζ'.1 j), ζ'.2)) = 0 := by
        have h3 := hmc.tendsto (stripTuple (E i) (p i) S Y ζ.2)
        rw [hmfix] at h3
        exact h3.eventually h1
      filter_upwards [h1, h2] with ζ' h3 h4
      refine Eventually.of_forall fun N => Finset.sum_eq_zero fun r _ => ?_
      rw [hav, h3, h4]
      simp
    have hmain := (hG i).bandAverage_of_strip hL hz.width_pos.le
      (mirrorAverage_facts hW₀ (E i) (p i) 2).1 (Θ := Θ) (X i) hζ ?_ ?_
    · rw [bandAverage_mirrorAverage] at hmain
      exact hmain
    · -- the lines of the strip
      rintro ⟨S, Y⟩ hY
      rw [hpt]
      change Y ∈ Icc 0 width at hY
      by_cases ht : ζ.2 ∈ tsupport Θ
      swap
      · have h1 : ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2), Θ ζ'.2 = 0 :=
          (continuous_snd.tendsto (stripTuple (E i) (p i) S Y ζ.2)).eventually
            (notMem_tsupport_iff_eventuallyEq.mp ht)
        filter_upwards [hzero S Y (Or.inr ht), h1] with ζ' h2 h3
        filter_upwards [h2] with N h4
        rw [h4, h3]
        simp
      by_cases hYc : Y ∈ Icc σ (width - σ)
      swap
      · filter_upwards [hzero S Y (Or.inl hYc), hend i Y hY hYc S ζ.2 ht hζL] with ζ' h2 h3
        filter_upwards [h2] with N h4
        rw [h4, h3]
        simp
      have hY₀ : Y ∈ Ioo 0 width := ⟨hσ.trans_le hYc.1, by linarith [hYc.2]⟩
      obtain ⟨d', M', H, hH⟩ := hz.exists_memberFrames hv (E i) (p i) i hY₀ S hζL (hpos _ ht)
      have hphys : (fun j => H j ((stripTuple (E i) (p i) S Y ζ.2).1 j)) =
          fun j => timeShift (z i Y) S (markTime ζ.2 j) := funext fun j => (hH.frame j).1
      -- the germ of one piece
      have hpiece (a) : ∃ b : Bool, ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2),
          ∀ᶠ N : ℕ in atTop, ∑ r ∈ translateBlock N, u i a (glideTuple (G i) r ζ') =
            (((P a).u (fun j => H j (flipPoint (E i) (p i) b (ζ'.1 j)), ζ'.2) : ℝ) : ℂ) := by
        by_cases h3 : (C a).i = i
        · simp only [u, if_pos h3]
          have h4 := hWgerm a S Y hY₀ ζ.2 hζL
          rw [h3] at h4
          exact h4 d' M' H hH
        · simp only [u, if_neg h3]
          refine ⟨false, ?_⟩
          have h4 : ((fun j => H j ((stripTuple (E i) (p i) S Y ζ.2).1 j),
              (stripTuple (E i) (p i) S Y ζ.2).2) : MarkedPoint m) ∉ tsupport (P a).u := by
            rw [hphys]
            intro h5
            have h6 : PeriodicRay v (∑ j, ζ.2 j) (timeShift (z i Y) S) := by
              rw [hζL]
              exact periodicRay_shiftPath (hz.rays_mem i Y hY) S
            obtain ⟨s₁, φ₁, d₁, M₁, heq, h7⟩ := (C a).exists_pieceRay hv hσ hz hB hη (hΦ a) h5 h6
              fun j => rfl
            obtain ⟨h8, -⟩ := hz.injective i (C a).i Y hY s₁
              ⟨hσ.le.trans h7.s_mem.1, by linarith [h7.s_mem.2]⟩ (S - φ₁) fun x => by
                have h9 := DFunLike.congr_fun heq (x - φ₁)
                rw [timeShift_apply, timeShift_apply, sub_add_cancel] at h9
                rw [← h9]
                congr 1
                ring
            exact h3 h8.symm
          have h5 := (continuous_moveMarks H).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp h4)
          filter_upwards [h5] with ζ' h6
          refine Eventually.of_forall fun N => ?_
          simp only [flipPoint, Bool.false_eq_true, if_false, Finset.sum_const_zero]
          rw [h6]
          simp
      choose b hb using hpiece
      -- the large weight in the frames
      have hbig : ∀ᶠ ζ' in 𝓝 (stripTuple (E i) (p i) S Y ζ.2),
          ∑ a, (P a).u (fun j => H j (ζ'.1 j), ζ'.2) =
            Θ ζ'.2 * stripWeight (X i) (G i) (E i) (p i) L ζ'.1 := by
        have h1 := (continuous_moveMarks H).tendsto (stripTuple (E i) (p i) S Y ζ.2)
        have h2 := hsum i Y hYc S ζ.2 ht hζL
        rw [hphys] at h1
        filter_upwards [h1.eventually h2, hcore i Y hYc S ζ.2 ht hζL d' M' H hH] with ζ' h3 h4
        rw [← h4]
        exact h3
      have hmir := hmc.tendsto (stripTuple (E i) (p i) S Y ζ.2)
      rw [hmfix] at hmir
      filter_upwards [eventually_all.mpr hb, hmir.eventually (eventually_all.mpr hb), hbig,
        hmir.eventually hbig] with ζ' h1 h2 h3 h4
      filter_upwards [eventually_all.mpr h1, eventually_all.mpr h2] with N h5 h6
      have h7 (ζ₁ : MarkedPoint m) : ∑ r ∈ translateBlock N, W₀ (glideTuple (G i) r ζ₁) =
          ∑ a, ∑ r ∈ translateBlock N, u i a (glideTuple (G i) r ζ₁) := Finset.sum_comm
      simp only [hav]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h7, h7, Finset.sum_congr rfl fun a _ => h5 a,
        Finset.sum_congr rfl fun a _ => h6 a, ← Finset.sum_add_distrib]
      have h8 (a) :
          (((P a).u (fun j => H j (flipPoint (E i) (p i) (b a) (ζ'.1 j)), ζ'.2) : ℝ) : ℂ) +
          (((P a).u (fun j => H j (flipPoint (E i) (p i) (b a)
            (bandMirror (E i) (p i) 2 (ζ'.1 j))), ζ'.2) : ℝ) : ℂ) =
          (((P a).u (fun j => H j (ζ'.1 j), ζ'.2) : ℝ) : ℂ) +
          (((P a).u (fun j => H j (bandMirror (E i) (p i) 2 (ζ'.1 j)), ζ'.2) : ℝ) : ℂ) := by
        cases b a
        · simp only [flipPoint, Bool.false_eq_true, if_false]
        · simp only [flipPoint, if_true, bandMirror_bandMirror]
          rw [add_comm]
      rw [Finset.sum_congr rfl fun a _ => h8 a, Finset.sum_add_distrib, ← Complex.ofReal_sum,
        ← Complex.ofReal_sum, h3]
      rw [h4, (hG i).stripWeight_mirror]
      push_cast
      ring
    · rintro ⟨S, Y⟩ hY
      rw [hpt]
      exact hzero S Y (Or.inl fun h => hY ⟨hσ.trans_le h.1, by linarith [h.2]⟩)
  · have h1 := RapidDecay.sum Finset.univ fun a _ => hWdecay a
    refine (congrArg RapidDecay (funext fun k => ?_)).mp h1
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single_of_mem (C a).i (Finset.mem_univ _) fun i _ hi => ?_]
    · simp only [u, if_true]
    · simp only [u, if_neg hi.symm]
      have h2 := freeChain_const_mul (closedMotions m (G i)) 0 fun _ : MarkedPoint m => (0 : ℂ)
      simpa only [zero_mul] using h2 k

end HearingTetrahedra.Wave.RowEvaluation
