import HearingTetrahedra.Wave.OrbitCover.OpticalBandDisk
import HearingTetrahedra.Wave.OrbitCover.OpticalBandNear
import HearingTetrahedra.Wave.OrbitCover.OpticalBandFill
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctMembers
import HearingTetrahedra.Wave.OrbitCover.OpticalEndRow
import HearingTetrahedra.Wave.OrbitCover.AltitudeCoverStatements

/-! # Orientation and period at a member of an optical component which carries no row

The composite motion of the unfolding of such a member reverses orientation and its least period
is the length of the component. No member of the component has a disk of translated rays, and no
member is isolated modulo time shifts, since the component contains a ray which carries a row. -/

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {L : ℝ}

/-- A linear isometry which fixes two orthonormal vectors and is not the identity reverses
orientation, and its fixed vectors normal to the first one are multiples of the second one. -/
theorem reflection_of_fixes_two (A : Point ≃ₗᵢ[ℝ] Point) {d e : Point} (hd : ‖d‖ = 1)
    (he : ‖e‖ = 1) (hed : ⟪e, d⟫ = 0) (hAd : A d = d) (hAe : A e = e) (hA : ¬ ∀ w, A w = w) :
    LinearMap.det (A.toLinearEquiv : Point →ₗ[ℝ] Point) = -1 ∧
      ∀ w, A w = w → ⟪w, d⟫ = 0 → ∃ b : ℝ, w = b • e := by
  have hde : ⟪d, e⟫ = 0 := by rw [real_inner_comm, hed]
  obtain ⟨B, hB0, hB1⟩ : ∃ B : OrthonormalBasis (Fin 3) ℝ Point, B 0 = d ∧ B 1 = e := by
    have horth : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![d, e, 0]) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rcases i with ⟨i, hi | hi⟩
        · subst hi; exact hd
        · rw [mem_singleton_iff] at hi; subst hi; exact he
      · rcases i with ⟨i, hi | hi⟩ <;> rcases j with ⟨j, hj | hj⟩ <;>
          (try rw [mem_singleton_iff] at hi) <;> (try rw [mem_singleton_iff] at hj) <;>
          subst hi <;> subst hj
        · exact absurd rfl hij
        · exact hde
        · exact hed
        · exact absurd rfl hij
    obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨B, hB 0 (Or.inl rfl), hB 1 (Or.inr rfl)⟩
  have hBB (i j : Fin 3) : ⟪B i, B j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp B.orthonormal i j
  have hA0 : A (B 0) = B 0 := by rw [hB0, hAd]
  have hA1 : A (B 1) = B 1 := by rw [hB1, hAe]
  have hexp (w : Point) : w = ⟪B 0, w⟫ • B 0 + ⟪B 1, w⟫ • B 1 + ⟪B 2, w⟫ • B 2 := by
    conv_lhs => rw [← B.sum_repr' w]
    rw [Fin.sum_univ_three]
  set a := ⟪B 2, A (B 2)⟫ with ha
  have h0 : ⟪B 0, A (B 2)⟫ = 0 := by
    conv_lhs => rw [← hA0]
    rw [A.inner_map_map, hBB, if_neg (by decide)]
  have h1 : ⟪B 1, A (B 2)⟫ = 0 := by
    conv_lhs => rw [← hA1]
    rw [A.inner_map_map, hBB, if_neg (by decide)]
  have hA2 : A (B 2) = a • B 2 := by
    conv_lhs => rw [hexp (A (B 2))]
    rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add]
  have haa : a * a = 1 := by
    have h2 := A.inner_map_map (B 2) (B 2)
    rw [hA2, real_inner_smul_left, real_inner_smul_right, hBB, if_pos rfl, mul_one] at h2
    exact h2
  have ha1 : a = -1 := by
    rcases mul_self_eq_one_iff.mp haa with h | h
    · refine absurd (fun w => ?_) hA
      conv_lhs => rw [hexp w]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hA0, hA1, hA2, h, one_smul, ← hexp]
    · exact h
  rw [ha1, neg_one_smul] at hA2
  refine ⟨?_, fun w hAw hwd => ⟨⟪B 1, w⟫, ?_⟩⟩
  · have hmat : LinearMap.toMatrix B.toBasis B.toBasis (A.toLinearEquiv : Point →ₗ[ℝ] Point) =
        Matrix.diagonal ![1, 1, -1] := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, B.repr_apply_apply]
      change ⟪B i, A (B j)⟫ = _
      fin_cases j
      · change ⟪B i, A (B 0)⟫ = _
        rw [hA0, hBB]
        fin_cases i <;> simp [Matrix.diagonal]
      · change ⟪B i, A (B 1)⟫ = _
        rw [hA1, hBB]
        fin_cases i <;> simp [Matrix.diagonal]
      · change ⟪B i, A (B 2)⟫ = _
        rw [hA2, inner_neg_right, hBB]
        fin_cases i <;> simp [Matrix.diagonal]
    rw [← LinearMap.det_toMatrix B.toBasis, hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  · have h2 : ⟪B 2, w⟫ = 0 := by
      have h3 := A.inner_map_map (B 2) w
      rw [hA2, hAw, inner_neg_left] at h3
      linarith
    have h4 : ⟪B 0, w⟫ = 0 := by rw [hB0, real_inner_comm, hwd]
    conv_lhs => rw [hexp w]
    rw [h2, h4, zero_smul, zero_smul, zero_add, add_zero, hB1]

private theorem continuous_shift (a : ℝ) : Continuous fun z : Path => timeShift z a :=
  ContinuousMap.continuous_precomp
    (⟨fun u => u + a, continuous_id.add_const a⟩ : C(ℝ, ℝ))

private theorem shift_shift (z : Path) (a b : ℝ) :
    timeShift (timeShift z a) b = timeShift z (b + a) := by
  ext1 u
  change z (u + b + a) = z (u + (b + a))
  rw [add_assoc]

private theorem shift_zero (z : Path) : timeShift z 0 = z := by
  ext1 u
  change z (u + 0) = z u
  rw [add_zero]

/-- The periods of a ray of the first active length are the multiples of that length. -/
theorem period_eq_int_mul (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {y : Path} (hy : PeriodicRay v L y) (θ : ℝ)
    (h : ∀ u, y (u + θ) = y u) : ∃ k : ℤ, θ = k * L := by
  have hsum := toIcoMod_add_toIcoDiv_zsmul hL 0 θ
  have hmem := toIcoMod_mem_Ico hL 0 θ
  rw [zero_add] at hmem
  rcases hmem.1.eq_or_lt with h0 | h0
  · refine ⟨toIcoDiv hL 0 θ, ?_⟩
    rw [← h0, zero_add, zsmul_eq_mul] at hsum
    exact hsum.symm
  · refine absurd ?_ (primitive_of_periodicRay hv hs hL hle hy ⟨h0, hmem.2⟩)
    ext1 u
    change y (u + toIcoMod hL 0 θ) = y u
    have hper := PeriodicRay.periodic hy
    rw [← hper.zsmul (toIcoDiv hL 0 θ) (u + toIcoMod hL 0 θ), add_assoc, hsum, h]

/-- **An unfolded ray with no fixed normal displacement is isolated** among the rays, modulo time
shifts. -/
theorem eventually_shift_of_no_normal (hv : AffineIndependent ℝ v) {y : Path} {n : ℕ}
    {τ : ℕ → ℝ} {d : ℕ → Point} {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}
    (h : Unfolding v y L n τ d M c)
    (hopen : ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → FollowsImageLaw v z)
    (hfix : ∀ w, (holonomy M n).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 → w = 0) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → ∃ a : ℝ, timeShift z a = y := by
  set θ : Path → ℝ := fun z => -⟪z 0 - y 0, d 0⟫ with hθ
  have hθc : Continuous θ :=
    (((continuous_eval_const 0).sub continuous_const).inner continuous_const).neg
  have hθ0 : θ y = 0 := by rw [hθ]; simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr h.count
  have hτ1 : 0 < τ 1 := h.zero ▸ h.mono 0
  have hτm : 0 < L - τ m := by
    have h1 := h.time_period 0
    rw [zero_add, h.zero, zero_add, hm] at h1
    exact sub_pos.mpr (h1 ▸ h.mono m)
  have hθsmall : ∀ᶠ z : Path in 𝓝 y, |θ z| ≤ τ 1 ∧ |θ z| ≤ L - τ m := by
    have h1 := hθc.abs.tendsto y
    rw [hθ0, abs_zero] at h1
    exact (h1.eventually_le_const hτ1).and (h1.eventually_le_const hτm)
  set p : Path → Point := fun z => z (θ z) - θ z • d 0 with hp
  have hpc : Continuous p :=
    (continuous_eval.comp (continuous_id.prodMk hθc)).sub (hθc.smul continuous_const)
  have hpin : ∀ᶠ z : Path in 𝓝 y, ∀ k, 0 < bary v k (p z) := by
    have h0 : p y = y 0 := by rw [hp]; simp [hθ0]
    refine eventually_all.mpr fun k => ?_
    have hb : Continuous (bary v k) := by
      unfold bary
      fun_prop
    refine (hb.comp hpc).continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < bary v k (p y)
    rw [h0]
    have h1 := h.inside 0 k
    rwa [h.zero] at h1
  filter_upwards [eventually_unfolding_near hv h hopen, hθsmall, hpin] with z hz hzθ hzp hzr
  have hz' := hz hzr
  change Unfolding v (timeShift z (θ z)) L n τ d M c at hz'
  have h0 : timeShift z (θ z) 0 = z (θ z) := by
    change z (0 + θ z) = z (θ z)
    rw [zero_add]
  have hback : z 0 = z (θ z) - θ z • d 0 := by
    have h1 := unfolding_straight hv hz' hm (u := -θ z) (by rw [abs_neg]; exact hzθ.1)
      (by rw [abs_neg]; exact hzθ.2) (by
        rw [h0, neg_smul, ← sub_eq_add_neg]
        exact hzp)
    rw [h0, neg_smul, ← sub_eq_add_neg] at h1
    have h2 : timeShift z (θ z) (-θ z) = z 0 := by
      change z (-θ z + θ z) = z 0
      rw [neg_add_cancel]
    rw [← h2]
    exact h1
  have hfixb : (holonomy M n).linearIsometryEquiv (z (θ z) - y 0) = z (θ z) - y 0 := by
    have h1 := (holonomy M n).map_vsub (timeShift z (θ z) 0) (y 0)
    rw [vsub_eq_sub, vsub_eq_sub, hz'.holonomy_return, h.holonomy_return, h0] at h1
    rw [h1]
    abel
  have hnormal : ⟪z (θ z) - y 0, d 0⟫ = 0 := by
    have h1 : z (θ z) - y 0 = (z 0 - y 0) + θ z • d 0 := by rw [hback]; abel
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.norm, one_pow,
      mul_one, hθ, add_neg_cancel]
  have hstart : timeShift z (θ z) 0 = y 0 := by
    rw [h0]
    exact sub_eq_zero.mp (hfix _ hfixb hnormal)
  exact ⟨θ z, DFunLike.coe_injective (unfolding_unique hv hz' h hstart)⟩

/-- Some time shift of the ray unfolds with a composite motion which is a translation. -/
private def HasTranslation (v : Tet) (L : ℝ) (y : Path) : Prop :=
  ∃ (a : ℝ) (n : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
    Unfolding v (timeShift y a) L n τ d M c ∧
      ∀ w, (holonomy M n).linearIsometryEquiv w = w

variable {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}

/-- **Orientation and period at a member which carries no row.** The rows carried by members of
the component are assumed optical. -/
theorem orientation_and_period_of_no_row (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i : Fin n} (hi : OpticalTwoMirror (rows i).row) {y₀ : Path} (hy₀ : y₀ ∈ rays v L)
    (hcar : Carries v L (range (timeShift y₀)) (rows i).contact)
    (hopt : ∀ y ∈ connectedComponentIn (rays v L) y₀, ∀ j,
      Carries v L (range (timeShift y)) (rows j).contact → OpticalTwoMirror (rows j).row)
    {y : Path} (hy : y ∈ connectedComponentIn (rays v L) y₀)
    (hno : ∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact) :
    (∀ (s : ℝ) (m : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point)
      (c : ℕ → Point), Unfolding v (timeShift y s) L m τ d M c →
        LinearMap.det ((holonomy M m).linearIsometryEquiv.toLinearEquiv :
          Point →ₗ[ℝ] Point) = -1) ∧
      ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L := by
  set C := connectedComponentIn (rays v L) y₀ with hC
  have hCr : C ⊆ rays v L := connectedComponentIn_subset _ _
  have hle : (L : WithTop ℝ) ≤ firstActive v := clock.ge
  have hy₀C : y₀ ∈ C := mem_connectedComponentIn hy₀
  have : PreconnectedSpace C :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  -- a member which carries a row has a chart
  have hchartAt (z : Path) (hz : z ∈ C) (j : Fin n)
      (hj : Carries v L (range (timeShift z)) (rows j).contact) :
      ∃ (J : Set ℝ) (cf : ℝ → Path), (0:ℝ) ∈ J ∧ BandChart (rays v L) J z cf := by
    rcases localOpticalChart_of_carried census (hopt z hz j hj) (hCr hz) hj with
      ⟨⟨cf, hcf⟩, -⟩ | ⟨⟨cf, hcf⟩, -⟩
    · exact ⟨Ioo (-1) 1, cf, ⟨by norm_num, by norm_num⟩, hcf⟩
    · exact ⟨Ico 0 1, cf, ⟨le_rfl, one_pos⟩, hcf⟩
  have hnotcar (z : Path) (hz : z ∈ C) (ht : HasTranslation v L z) (j : Fin n) :
      ¬ Carries v L (range (timeShift z)) (rows j).contact := by
    intro hj
    obtain ⟨J, cf, h0, hcf⟩ := hchartAt z hz j hj
    obtain ⟨a, m, τ, d, M, c, hU, hid⟩ := ht
    exact false_of_identity_unfolding hv hU hid hcf h0 (a := a) (by rw [hcf.zero])
  -- the image law near a time shift of a member which carries no row
  have hlawnear (z : Path) (hz : z ∈ C)
      (hzno : ∀ j, ¬ Carries v L (range (timeShift z)) (rows j).contact) (a : ℝ) :
      ∀ᶠ w : Path in 𝓝 (timeShift z a), w ∈ rays v L → FollowsImageLaw v w := by
    obtain ⟨hlaw, -, -, hcard, -, -⟩ :=
      opticalMember hs clock census proper hi hy₀ hcar hz hzno
    exact eventually_followsImageLaw_of_no_vertex hv hs hL hle (hlaw.timeShift a)
      (fun t => hcard (t + a))
  -- translation members form a clopen part of the component
  have hopenT (z : Path) (hz : z ∈ C) (ht : HasTranslation v L z) :
      ∀ᶠ w : Path in 𝓝 z, w ∈ rays v L → HasTranslation v L w := by
    have hzno := hnotcar z hz ht
    obtain ⟨a, m, τ, d, M, c, hU, hid⟩ := ht
    have h1 := eventually_unfolding_near hv hU (hlawnear z hz hzno a)
    filter_upwards [((continuous_shift a).tendsto z).eventually h1] with w hw hwr
    have h2 := hw (periodicRay_shiftPath hwr a)
    rw [shift_shift] at h2
    exact ⟨_, m, τ, d, M, c, h2, hid⟩
  have hclosedT (z : Path) (hz : z ∈ C)
      (hcl : z ∈ closure {w | w ∈ C ∧ HasTranslation v L w}) : HasTranslation v L z := by
    rw [mem_closure_iff_frequently] at hcl
    -- a chart at `z` excludes translation members near `z`
    have hchart_false (J : Set ℝ) (cf : ℝ → Path) (a s : ℝ) (hsJ : s ∈ J)
        (hcf : BandChart (rays v L) J (timeShift z a) cf) (hcs : cf s = timeShift z a) :
        False := by
      have h1 := hcf.eventually_shift hsJ 0 isOpen_univ (mem_univ s)
      rw [shift_zero, hcs] at h1
      obtain ⟨w, ⟨hwC, hwt⟩, hw⟩ :=
        (hcl.and_eventually (((continuous_shift a).tendsto z).eventually h1)).exists
      obtain ⟨t, ht, θ, hθ⟩ := hw (periodicRay_shiftPath (hCr hwC) a)
      obtain ⟨b, m, τ, d, M, c, hU, hid⟩ := hwt
      refine false_of_identity_unfolding hv hU hid hcf ht.2 (a := b - a + θ) ?_
      rw [← shift_shift, hθ, shift_shift, sub_add_cancel]
    have hzno (j : Fin n) : ¬ Carries v L (range (timeShift z)) (rows j).contact := by
      intro hj
      obtain ⟨J, cf, h0, hcf⟩ := hchartAt z hz j hj
      have h1 : timeShift z 0 = z := shift_zero z
      exact hchart_false J cf 0 0 h0 (h1.symm ▸ hcf) (by rw [hcf.zero, h1])
    obtain ⟨hlaw, -, -, hcard, hchart, htr⟩ :=
      opticalMember hs clock census proper hi hy₀ hcar hz hzno
    obtain ⟨s, -, hin⟩ := htr 0 1 one_pos
    have hin' (k : Face) : 0 < bary v k (timeShift z s 0) := by
      change 0 < bary v k (z (0 + s))
      rw [zero_add]
      exact hin k
    obtain ⟨m, τ, d, M, c, hU, -⟩ := exists_unfolding hv hL
      (periodicRay_shiftPath (hCr hz) s) (hlaw.timeShift s) (fun t => hchart (t + s)) hin'
    by_cases hid : ∀ w, (holonomy M m).linearIsometryEquiv w = w
    · exact ⟨s, m, τ, d, M, c, hU, hid⟩
    have hd : d m = d 0 := by simpa using hU.dir_period 0
    have hAd : (holonomy M m).linearIsometryEquiv (d 0) = d 0 := by
      conv_lhs => rw [← hd]
      exact hU.holonomy_dir m
    by_cases hfix : ∀ w, (holonomy M m).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 → w = 0
    · have h1 := eventually_shift_of_no_normal hv hU (hlawnear z hz hzno s) hfix
      obtain ⟨w, ⟨hwC, hwt⟩, hw⟩ :=
        (hcl.and_eventually (((continuous_shift s).tendsto z).eventually h1)).exists
      obtain ⟨a, ha⟩ := hw (periodicRay_shiftPath (hCr hwC) s)
      rw [shift_shift] at ha
      change timeShift w (a + s) = timeShift z s at ha
      obtain ⟨b, m', τ', d', M', c', hU', hid'⟩ := hwt
      refine ⟨s + (b - (a + s)), m', τ', d', M', c', ?_, hid'⟩
      rwa [add_comm, ← shift_shift, ← ha, shift_shift, sub_add_cancel]
    · push Not at hfix
      obtain ⟨u, huA, hud, hu0⟩ := hfix
      set e := ‖u‖⁻¹ • u with he
      have hen : ‖e‖ = 1 := by
        rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have heA : (holonomy M m).linearIsometryEquiv e = e := by rw [he, map_smul, huA]
      have hed : ⟪e, d 0⟫ = 0 := by rw [he, real_inner_smul_left, hud, mul_zero]
      obtain ⟨-, hspan⟩ := reflection_of_fixes_two _ (hU.norm 0) hen hed hAd heA hid
      obtain ⟨cf, hcf⟩ := exists_bandChart_of_followsImageLaw hv hs hL hle hU
        (hlaw.timeShift s) (fun t => hcard (t + s)) hen heA hed hspan
        (period_eq_int_mul hv hs hL hle (periodicRay_shiftPath (hCr hz) s))
      exact (hchart_false (Ioo (-1) 1) cf s 0 ⟨by norm_num, by norm_num⟩ hcf hcf.zero).elim
  have hnoT (z : Path) (hz : z ∈ C) : ¬ HasTranslation v L z := by
    intro ht
    set S : Set C := {w | HasTranslation v L w.1} with hS
    have hSo : IsOpen S := by
      refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
      filter_upwards [(continuous_subtype_val.tendsto w).eventually (hopenT w.1 w.2 hw)]
        with u hu
      exact hu (hCr u.2)
    have hSc : IsClosed S := by
      refine isClosed_of_closure_subset fun w hw => hclosedT w.1 w.2 ?_
      rw [closure_subtype] at hw
      refine closure_mono ?_ hw
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    have huniv := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨⟨z, hz⟩, ht⟩
    have h0 : (⟨y₀, hy₀C⟩ : C) ∈ S := huniv ▸ mem_univ _
    exact hnotcar y₀ hy₀C h0 i hcar
  have hray : PeriodicRay v L y := hCr hy
  refine ⟨fun s m τ d M c hU => ?_, period_eq_int_mul hv hs hL hle hray⟩
  have hid : ¬ ∀ w, (holonomy M m).linearIsometryEquiv w = w :=
    fun hid => hnoT y hy ⟨s, m, τ, d, M, c, hU, hid⟩
  have hd : d m = d 0 := by simpa using hU.dir_period 0
  have hAd : (holonomy M m).linearIsometryEquiv (d 0) = d 0 := by
    conv_lhs => rw [← hd]
    exact hU.holonomy_dir m
  by_cases hfix : ∀ w, (holonomy M m).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 → w = 0
  · -- the orbit of `y` would be a clopen part of the component
    set T : Set C := {w | w.1 ∈ range (timeShift y)} with hT
    have hTc : IsClosed T := by
      have horb : range (timeShift y) = timeShift y '' Icc 0 L := by
        refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨a, rfl⟩
        obtain ⟨b, hb, hab⟩ := (PeriodicRay.periodic hray).exists_mem_Ico₀ hL a
        refine ⟨toIcoMod hL 0 a, ?_, ?_⟩
        · have h1 := toIcoMod_mem_Ico hL 0 a
          rw [zero_add] at h1
          exact Ico_subset_Icc_self h1
        · ext1 u
          change y (u + toIcoMod hL 0 a) = y (u + a)
          have h2 := toIcoMod_add_toIcoDiv_zsmul hL 0 a
          rw [← (PeriodicRay.periodic hray).zsmul (toIcoDiv hL 0 a) (u + toIcoMod hL 0 a),
            add_assoc, h2]
      have hc : Continuous fun a : ℝ => timeShift y a := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact y.continuous.comp (continuous_snd.add continuous_fst)
      have h1 : IsClosed (range (timeShift y)) := horb ▸ (isCompact_Icc.image hc).isClosed
      exact h1.preimage continuous_subtype_val
    have hTo : IsOpen T := by
      refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
      obtain ⟨b, hb⟩ := hw
      have h1 := eventually_shift_of_no_normal hv hU (hlawnear y hy hno s) hfix
      have h2 : timeShift w.1 (s - b) = timeShift y s := by
        rw [← hb, shift_shift, sub_add_cancel]
      have h3 := ((continuous_shift (s - b)).comp continuous_subtype_val).tendsto w
      change Tendsto (fun u : C => timeShift u.1 (s - b)) (𝓝 w)
        (𝓝 (timeShift w.1 (s - b))) at h3
      rw [h2] at h3
      filter_upwards [h3.eventually h1] with u hu
      obtain ⟨a, ha⟩ := hu (periodicRay_shiftPath (hCr u.2) _)
      rw [shift_shift] at ha
      refine ⟨s - (a + (s - b)), ?_⟩
      rw [sub_eq_neg_add, ← shift_shift, ← ha, shift_shift, neg_add_cancel, shift_zero]
    have huniv := IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨⟨y, hy⟩, 0, shift_zero y⟩
    have h0 : (⟨y₀, hy₀C⟩ : C) ∈ T := huniv ▸ mem_univ _
    obtain ⟨b, hb⟩ := h0
    change timeShift y b = y₀ at hb
    rw [← hb, range_timeShift_eq_of_shift] at hcar
    exact absurd hcar (hno i)
  · push Not at hfix
    obtain ⟨u, huA, hud, hu0⟩ := hfix
    set e := ‖u‖⁻¹ • u with he
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    have heA : (holonomy M m).linearIsometryEquiv e = e := by rw [he, map_smul, huA]
    have hed : ⟪e, d 0⟫ = 0 := by rw [he, real_inner_smul_left, hud, mul_zero]
    exact (reflection_of_fixes_two _ (hU.norm 0) hen hed hAd heA hid).1

end HearingTetrahedra.Wave.OrbitCover
