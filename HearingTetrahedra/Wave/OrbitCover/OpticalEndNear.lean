import HearingTetrahedra.Wave.OrbitCover.OpticalEndChart
import HearingTetrahedra.Wave.OrbitCover.OpticalEndPassage
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorCover

/-!
# The rays near the ray of an optical row

A periodic ray near the ray of an optical two-mirror row either meets the active edge, and then
it is this ray up to a time shift, or it passes around the edge, and then it belongs to the
glide band on the side of the turn.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace ComplexConjugate Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {D : EdgeWedge v (edgeRegion v i j)} {p q g g' : Point}
  {ψ φ χ ρ h h' σ L δ η b S d c : ℝ} {m : ℤ} {y : Path} {cf : ℝ → Path}

/-- **A passing ray on the side of the turn is a member of the band.** -/
theorem EndBand.eq_member (E : EndBand D k l p q g g' χ h L δ η b S y cf)
    (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m) (H : D.Walls i j)
    (hv : AffineIndependent ℝ v) (hcover : ∀ n : Face, n = i ∨ n = j ∨ n = k ∨ n = l)
    (hkj : k ≠ i ∧ k ≠ j) (hlj : l ≠ i ∧ l ≠ j) {z : Path} {Γ : ℝ → Phase v}
    (Z : PassingRay v i j k l L δ b z Γ) {s r : ℝ} (hs' : s = ⟪z (-δ) - D.foot + δ • p, g⟫)
    (hr' : r = ⟪z (-δ) - D.foot + δ • p, p⟫) (hs : s ∈ Ioo 0 S) (hr₁ : |r| < δ / 2)
    (hr₂ : |r| < η) (h₁ : (wedgeLine D p g χ s (-δ + r)).arg + χ ∈ Ioo 0 (Real.pi / D.ν))
    (h₂ : 2 * m * (Real.pi / D.ν) - ((wedgeLine D p g χ s (δ + r)).arg + χ) ∈
      Ioo 0 (Real.pi / D.ν)) : z = timeShift (cf s) r := by
  have hδ := E.δ_pos
  have hle : -δ ≤ δ := by linarith
  have hr₁' := abs_lt.mp hr₁
  have hr₂' := abs_lt.mp hr₂
  have hs0 : s ∈ Ico 0 S := Ioo_subset_Ico_self hs
  have hπ := H.opening
  obtain ⟨hp, hq, hz, -, -⟩ := F.displacement hv hcover hkj hlj Z hs' hr'
  obtain ⟨-, -, hper, hmom⟩ := Z.return_eq hv hcover hkj hlj
  have wedge := F.eq_edgePiece H hv hcover hkj hlj Z hs' hr' hs.1
    ⟨by linarith [h₁.1, hπ.1, Real.pi_pos], by linarith [h₁.2, hπ.2]⟩
  have hin (t : ℝ) (n : Face) : 0 ≤ bary v n (z t) := by
    rw [← Z.space_eq, ← lift_space]
    exact (lift (Γ t)).property.1 n
  have zδ : z δ = D.foot + s • g' + (δ + r) • q := by
    rw [wedge δ (right_mem_Icc.mpr hle), F.edgePiece_after H (Ioo_subset_Icc_self h₂)]
  have first (t : ℝ) (ht : t ∈ Icc δ b) : z t = cf s (t + r) := by
    rw [fold_forward Z.normalized Z.space_eq (grad_ne_zero hv k) (fun t => hin t k)
      (fun t ht n hn => by
        rcases hcover n with h | h | h | h <;> rw [h]
        · exact (Z.first t ht).1
        · exact (Z.first t ht).2.1
        · exact absurd h hn
        · exact (Z.first t ht).2.2) t ht, hq, zδ,
      E.at_first s hs0 (t + r) ⟨by linarith [ht.1], by linarith [ht.2]⟩, mirrorPiece]
    congr 1
    module
  have second (t : ℝ) (ht : t ∈ Icc b (L - δ)) : z t = cf s (t + r) := by
    rw [fold_backward Z.normalized Z.space_eq (grad_ne_zero hv l) (fun t => hin t l)
      (fun t ht n hn => by
        rcases hcover n with h | h | h | h <;> rw [h]
        · exact (Z.second t ht).1
        · exact (Z.second t ht).2.1
        · exact (Z.second t ht).2.2
        · exact absurd h hn)
      (by
        rw [hper]
        exact (Z.off_edge (-δ) (left_mem_Icc.mpr hle)).2 l hlj.1 hlj.2) t ht, hmom, hper, hp, hz,
      E.at_second s hs0 (t + r) ⟨by linarith [ht.1], by linarith [ht.2]⟩, mirrorPiece]
    congr 1
    module
  have hL : 0 < L := by linarith [E.left, E.right, E.η_pos]
  have main (t : ℝ) (ht : t ∈ Ico (-δ) (L - δ)) : z t = cf s (t + r) := by
    rcases le_total t δ with h | h
    · rw [wedge t ⟨ht.1, h⟩, E.at_edge s hs0 (t + r) ⟨by linarith [ht.1], by linarith⟩]
    · rcases le_total t b with h' | h'
      · exact first t ⟨h, h'⟩
      · exact second t ⟨h', ht.2.le⟩
  have zper : Function.Periodic z L :=
    PeriodicRay.periodic ⟨Γ, Z.normalized, Z.covariant, Z.space_eq⟩
  have cper := PeriodicRay.periodic (E.ray s hs0)
  refine ContinuousMap.ext fun u => ?_
  have hu := toIcoMod_mem_Ico hL (-δ) u
  rw [neg_add_eq_sub] at hu
  have h1 := main _ hu
  rw [toIcoMod, zper.sub_zsmul_eq] at h1
  rw [h1, timeShift_apply, sub_add_eq_add_sub, cper.sub_zsmul_eq]

/-- The azimuth of the ray after the edge is not that of a turn to the other side. -/
theorem EndFrame.cosine_ne (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m)
    (hν : ∀ n : ℤ, D.ν ≠ n) :
    Real.cos (D.ν * φ) ≠ Real.cos (D.ν * (ψ - σ * Real.pi)) := by
  have hν0 := D.ν_pos
  have h1 : Real.cos (D.ν * φ) = Real.cos (D.ν * (ψ + σ * Real.pi)) := by
    rw [← Real.cos_neg (D.ν * (ψ + σ * Real.pi)),
      ← Real.cos_add_int_mul_two_pi (-(D.ν * (ψ + σ * Real.pi))) m, F.optical]
    congr 1
    field_simp
    ring
  have h2 : 0 < Real.sin (D.ν * ψ) := by
    have h3 := F.mem_ψ
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hν0 h3.1) ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hν0).mp h3.2
  have h3 : Real.sin (D.ν * (σ * Real.pi)) ≠ 0 := by
    intro h4
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h4
    have h5 : (n : ℝ) = D.ν * σ := mul_right_cancel₀ Real.pi_ne_zero (by rw [hn]; ring)
    rcases F.sign with h | h
    · exact hν n (by rw [h5, h, mul_one])
    · exact hν (-n) (by push_cast; rw [h5, h]; ring)
  rw [h1, mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  intro h4
  exact mul_ne_zero h2.ne' h3 (by linarith)

/-- **The rays near the ray of an optical row** are the time shifts of the members of its glide
band with small displacement. -/
theorem EndBand.eventually_member {B P Q : Point} {κ : ℝ}
    (E : EndBand D k l p q g g' χ h L δ η b S y cf)
    (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m) (H : D.Walls i j)
    (T : MirrorTriangle v i j k l D.foot B P Q κ L) (hν : ∀ n : ℤ, D.ν ≠ n)
    (R : EndRay v i j k l D.foot p q L d c y) (hvis : OrderedVisits y L (D.foot, P, Q))
    (hb : b ∈ Ioo d c) (hd : 2 * δ < d) (hc : 2 * δ < L - c)
    (hoff : ∀ t ∈ Icc (-δ) δ, 0 < bary v k (y t) ∧ 0 < bary v l (y t)) :
    ∀ S₁ ∈ Ioc 0 S, ∀ᶠ z in 𝓝 y, z ∈ rays v L →
      ∃ s ∈ Ico 0 S₁, z ∈ range (timeShift (cf s)) := by
  intro S₁ hS₁
  have hδ := E.δ_pos
  have hη := E.η_pos
  have hdc := R.d_lt
  have hle : -δ ≤ δ := by linarith
  have hπ := H.opening
  have hπ0 := Real.pi_pos
  have hρ := F.speed
  have hkj : k ≠ i ∧ k ≠ j := ⟨T.ne_ik.symm, T.ne_jk.symm⟩
  have hlj : l ≠ i ∧ l ≠ j := ⟨T.ne_il.symm, T.ne_jl.symm⟩
  have yin := PeriodicRay.inside R.ray
  obtain ⟨ε, hε, before, after⟩ := F.exists_cone
  -- the displacement of a path
  let sz : Path → ℝ := fun z => ⟪z (-δ) - D.foot + δ • p, g⟫
  let rz : Path → ℝ := fun z => ⟪z (-δ) - D.foot + δ • p, p⟫
  have hev (t : ℝ) : Tendsto (fun z : Path => z t) (𝓝 y) (𝓝 (y t)) :=
    (continuous_eval_const (F := Path) t).tendsto y
  have y0 : y (-δ) - D.foot + δ • p = 0 := by
    rw [R.arrive (-δ) ⟨by linarith, by linarith⟩]
    module
  have hw : Tendsto (fun z : Path => z (-δ) - D.foot + δ • p) (𝓝 y) (𝓝 0) := by
    have h1 := ((hev (-δ)).sub_const D.foot).add_const (δ • p)
    rwa [y0] at h1
  have hsz : Tendsto sz (𝓝 y) (𝓝 0) := by
    have h1 := hw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := g))
    rwa [inner_zero_left] at h1
  have hrz : Tendsto rz (𝓝 y) (𝓝 0) := by
    have h1 := hw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := p))
    rwa [inner_zero_left] at h1
  have hsa : Tendsto (fun z => |sz z|) (𝓝 y) (𝓝 0) := by
    have h1 := hsz.abs
    rwa [abs_zero] at h1
  have hra : Tendsto (fun z => |rz z|) (𝓝 y) (𝓝 0) := by
    have h1 := hrz.abs
    rwa [abs_zero] at h1
  have e₁ := hsa.eventually (gt_mem_nhds hS₁.1)
  have e₂ := hsa.eventually (gt_mem_nhds (show 0 < ε * (δ / 2) by positivity))
  have e₃ := hra.eventually (gt_mem_nhds (half_pos hδ))
  have e₄ := hra.eventually (gt_mem_nhds hη)
  -- the turn to the other side
  have turned (t : ℝ) (ht : t ≠ 0) : Tendsto (fun z : Path =>
      (((-1 : ℝ) : ℂ) * wedgeLine D p g χ (sz z) (t + rz z)).arg + (χ + -(σ * Real.pi))) (𝓝 y)
      (𝓝 ((((-1 : ℝ) : ℂ) * wedgeLine D p g χ 0 t).arg + (χ + -(σ * Real.pi)))) := by
    have h1 : Tendsto (fun z : Path => (sz z, t + rz z)) (𝓝 y) (𝓝 (0, t)) := by
      have h2 := hsz.prodMk_nhds (hrz.const_add t)
      rwa [add_zero] at h2
    have h2 := ((continuous_wedgeLine (D := D) (p := p) (g := g) (χ := χ)).tendsto (0, t)).comp h1
    have h3 : ((-1 : ℝ) : ℂ) * wedgeLine D p g χ 0 t ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      rw [Complex.im_ofReal_mul, F.wedgeLine_im, zero_mul, zero_add]
      exact mul_ne_zero (by norm_num) (mul_ne_zero ht F.speed_ne)
    exact ((Complex.continuousAt_arg h3).tendsto.comp (h2.const_mul _)).add_const _
  have value (t τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (h0 : 0 < -(τ * t)) :
      (((-1 : ℝ) : ℂ) * wedgeLine D p g χ 0 t).arg = τ * (σ * (Real.pi / 2)) := by
    have h1 : ((-1 : ℝ) : ℂ) * wedgeLine D p g χ 0 t =
        ((-(τ * t) * ρ : ℝ) : ℂ) * (((τ * σ : ℝ) : ℂ) * Complex.I) := by
      have h2 : (τ : ℂ) * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> push_cast <;> ring
      rw [F.wedgeLine_eq]
      push_cast
      linear_combination (t : ℂ) * ρ * σ * Complex.I * h2
    rw [h1, Complex.arg_real_mul _ (mul_pos h0 hρ)]
    rcases hτ with h | h <;> rcases F.sign with h' | h' <;> rw [h, h'] <;> push_cast
    · rw [one_mul, one_mul, Complex.arg_I]
      ring
    · rw [one_mul, neg_one_mul, Complex.arg_neg_I]
      ring
    · rw [mul_one, neg_one_mul, Complex.arg_neg_I]
      ring
    · rw [neg_mul_neg, one_mul, one_mul, Complex.arg_I]
      ring
  have e₅ := (turned (-δ) (by linarith)).eventually
    (Ioo_mem_nhds (a := 0) (b := Real.pi / D.ν)
      (by
        rw [value (-δ) 1 (Or.inl rfl) (by linarith), F.middle]
        linarith [F.mem_ψ.1])
      (by
        rw [value (-δ) 1 (Or.inl rfl) (by linarith), F.middle]
        linarith [F.mem_ψ.2]))
  have region (x : Point) (h1 : 0 < bary v i x ∨ 0 < bary v j x) (h2 : 0 < bary v k x)
      (h3 : 0 < bary v l x) : x ∈ edgeRegion v i j := by
    refine ⟨h1, fun n hi hj => ?_⟩
    rcases T.cover n with h | h | h | h
    · exact absurd h hi
    · exact absurd h hj
    · rw [h]; exact h2
    · rw [h]; exact h3
  have yδ := hoff δ (right_mem_Icc.mpr hle)
  have cδ : D.cosine (y δ) = Real.cos (D.ν * φ) := by
    have h1 : D.pos (y δ) = ((δ * ρ : ℝ) : ℂ) * direction φ := by
      have h2 : D.pos (y δ) = D.planar (δ • q) := by
        rw [EdgeWedge.pos, EdgeWedge.planar, R.depart δ ⟨hδ.le, by linarith⟩, add_sub_cancel_left]
      rw [h2, D.planar_smul, F.planar_q]
      push_cast
      ring
    rw [EdgeWedge.cosine, h1, Complex.arg_real_mul _ (mul_pos hδ hρ), direction,
      Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
    exact ⟨by linarith [F.mem_φ.1], by linarith [F.mem_φ.2, hπ.2]⟩
  have e₆ : ∀ᶠ z : Path in 𝓝 y, D.cosine (z δ) ≠ Real.cos (D.ν *
      ((((-1 : ℝ) : ℂ) * wedgeLine D p g χ (sz z) (δ + rz z)).arg + (χ + -(σ * Real.pi)))) := by
    have h1 := (D.continuousAt_cosine (yin δ) (region _
      (Or.inl (R.first δ ⟨hδ, by linarith⟩).1) yδ.1 yδ.2)).tendsto.comp (hev δ)
    have h2 := (Real.continuous_cos.tendsto _).comp ((turned δ hδ.ne').const_mul D.ν)
    have h3 := (h1.sub h2).eventually_ne (b₂ := 0) (by
      rw [cδ, value δ (-1) (Or.inr rfl) (by linarith), F.middle, sub_ne_zero]
      have h4 : -1 * (σ * (Real.pi / 2)) + (ψ + σ * (Real.pi / 2) + -(σ * Real.pi)) =
          ψ - σ * Real.pi := by ring
      rw [h4]
      exact F.cosine_ne hν)
    exact h3.mono fun z hz h4 => hz (sub_eq_zero.mpr h4)
  -- the windows
  have hbar (n : Face) : IsOpen {x : Point | 0 < bary v n x} :=
    isOpen_lt continuous_const (continuous_bary n)
  have ev₀ := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc
    ((hbar k).inter (hbar l)) hoff
  have ev₁ := ContinuousMap.eventually_mapsTo (f := y) (isCompact_Icc (a := δ) (b := b))
    ((hbar i).inter ((hbar j).inter (hbar l)))
    fun t ht => R.first t ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩
  have ev₂ := ContinuousMap.eventually_mapsTo (f := y) (isCompact_Icc (a := b) (b := L - δ))
    ((hbar i).inter ((hbar j).inter (hbar k)))
    fun t ht => R.second t ⟨by linarith [ht.1, hb.1], by linarith [ht.2]⟩
  have side_k (t : ℝ) (ht : t ∈ Ico 0 d) : 0 < bary v k (y t) := by
    rw [R.depart t ⟨ht.1, ht.2.le⟩, bary_along]
    have h1 := R.hit_k
    rw [bary_along] at h1
    have h3 := R.foot_k
    have h4 : ⟪grad v k, q⟫ < 0 := by
      by_contra! h5
      linarith [mul_nonneg R.d_pos.le h5]
    have h5 : (d - t) * ⟪grad v k, q⟫ < 0 := mul_neg_of_pos_of_neg (by linarith [ht.2]) h4
    linarith
  have side_l (t : ℝ) (ht : t ∈ Ioc c L) : 0 < bary v l (y t) := by
    have h0 : y t = y (t - L) := by
      rw [← PeriodicRay.periodic R.ray (t - L), sub_add_cancel]
    rw [h0, R.arrive (t - L) ⟨by linarith [ht.1], by linarith [ht.2]⟩, bary_along]
    have h1 := R.hit_l
    rw [bary_along] at h1
    have h3 := R.foot_l
    have h4 : 0 < ⟪grad v l, p⟫ := by
      by_contra! h5
      linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith [R.c_lt] : c - L ≤ 0) h5]
    have h5 : 0 < (t - c) * ⟪grad v l, p⟫ := mul_pos (by linarith [ht.1]) h4
    linarith
  obtain ⟨ε₁, hε₁, ε₁a, ε₁b⟩ : ∃ ε, 0 < ε ∧ δ ≤ d - ε ∧ d + ε ≤ b :=
    ⟨min (d - δ) (b - d), lt_min (by linarith) (by linarith [hb.1]),
      by linarith [min_le_left (d - δ) (b - d)], by linarith [min_le_right (d - δ) (b - d)]⟩
  obtain ⟨ε₂, hε₂, ε₂a, ε₂b⟩ : ∃ ε, 0 < ε ∧ b ≤ c - ε ∧ c + ε ≤ L - δ :=
    ⟨min (c - b) (L - c - δ), lt_min (by linarith [hb.2]) (by linarith),
      by linarith [min_le_left (c - b) (L - c - δ)],
      by linarith [min_le_right (c - b) (L - c - δ)]⟩
  have touch₁ := eventually_contact (v := v) (L := L) (y := y) (m := k) (c := d) hε₁
    (side_k _ ⟨by linarith, by linarith⟩)
    (R.second _ ⟨by linarith, by linarith [hb.2, R.c_lt]⟩).2.2
    (by rw [R.depart d ⟨R.d_pos.le, le_rfl⟩, R.hit_k])
  have touch₂ := eventually_contact (v := v) (L := L) (y := y) (m := l) (c := c) hε₂
    (R.first _ ⟨by linarith [hb.1, R.d_pos], by linarith⟩).2.2
    (side_l _ ⟨by linarith, by linarith⟩)
    (by
      rw [← sub_add_cancel c L, PeriodicRay.periodic R.ray (c - L),
        R.arrive (c - L) ⟨le_rfl, by linarith [R.c_lt]⟩, R.hit_l])
  filter_upwards [ev₀, ev₁, ev₂, touch₁, touch₂, e₁, e₂, e₃, e₄, e₅, e₆] with z z₀ z₁ z₂ z₃ z₄
    f₁ f₂ f₃ f₄ f₅ f₆ hz
  have zlip := lipschitz_of_periodicRay hz
  have zper := PeriodicRay.periodic hz
  have zin := PeriodicRay.inside hz
  obtain ⟨t₁, ht₁, n₁, k₁⟩ := z₃ hz
  obtain ⟨t₂, ht₂, n₂, k₂⟩ := z₄ hz
  have ht₁' : t₁ ∈ Icc δ b := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have ht₂' : t₂ ∈ Icc b (L - δ) := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have c₁ : bary v k (z t₁) = 0 := by
    have h1 := z₁ ht₁'
    rcases T.cover n₁ with h | h | h | h <;> rw [h] at k₁
    · exact absurd h1.1 (not_lt.mpr k₁)
    · exact absurd h1.2.1 (not_lt.mpr k₁)
    · exact le_antisymm k₁ (zin _ _)
    · exact absurd h1.2.2 (not_lt.mpr k₁)
  have c₂ : bary v l (z t₂) = 0 := by
    have h1 := z₂ ht₂'
    rcases T.cover n₂ with h | h | h | h <;> rw [h] at k₂
    · exact absurd h1.1 (not_lt.mpr k₂)
    · exact absurd h1.2.1 (not_lt.mpr k₂)
    · exact absurd h1.2.2 (not_lt.mpr k₂)
    · exact le_antisymm k₂ (zin _ _)
  by_cases hW : ∀ t ∈ Icc (-δ) δ, z t ∈ edgeRegion v i j
  · -- the ray passes around the edge
    obtain ⟨Γ, hΓ, hcov, hs⟩ := hz
    have Z : PassingRay v i j k l L δ b z Γ :=
      { normalized := hΓ
        covariant := hcov
        space_eq := hs
        δ_pos := hδ
        off_edge := hW
        first := fun t ht => z₁ ht
        second := fun t ht => z₂ ht
        touch_k := ⟨t₁, ht₁', c₁⟩
        touch_l := ⟨t₂, ht₂', c₂⟩ }
    have fr := abs_lt.mp f₃
    rcases lt_trichotomy (sz z) 0 with h0 | h0 | h0
    · refine absurd ?_ f₆
      refine F.cosine_line T.independent T.cover hkj hlj Z rfl rfl (τ := -1)
        (ω := -(σ * Real.pi)) (by norm_num) (by linarith) ?_
        ⟨by linarith [f₅.1], by linarith [f₅.2, hπ.2]⟩ δ (right_mem_Icc.mpr hle)
      rw [direction]
      rcases F.sign with h | h <;> rw [h] <;> push_cast
      · rw [one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      · rw [neg_one_mul, neg_neg, Complex.exp_pi_mul_I]
    · obtain ⟨-, -, -, -, f⟩ := F.displacement T.independent T.cover hkj hlj Z
        (s := sz z) (r := rz z) rfl rfl
      have ht : -rz z ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
      have h1 := (f _ ht).1
      rw [h0, neg_add_cancel] at h1
      have h2 := D.distSq_pos' (zin _) (hW _ ht)
      rw [h1] at h2
      refine absurd h2 (not_lt.mpr (le_of_eq ?_))
      ring
    · rw [abs_of_pos h0] at f₁ f₂
      have h2 : ε * (δ / 2) ≤ ε * -(-δ + rz z) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      have h3 : ε * (δ / 2) ≤ ε * (δ + rz z) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      refine ⟨sz z, ⟨h0.le, f₁⟩, rz z, ?_⟩
      exact (E.eq_member F H T.independent T.cover hkj hlj Z rfl rfl ⟨h0, f₁.trans_le hS₁.2⟩ f₃ f₄
        (before _ _ (by linarith) (by rw [abs_of_pos h0]; exact f₂.trans_le h2))
        (after _ _ (by linarith) (by rw [abs_of_pos h0]; exact f₂.trans_le h3))).symm
  · -- the ray meets the edge
    push Not at hW
    obtain ⟨t₀, ht₀, h1⟩ := hW
    have h2 : ¬(0 < bary v i (z t₀) ∨ 0 < bary v j (z t₀)) :=
      fun h => h1 (region _ h (z₀ ht₀).1 (z₀ ht₀).2)
    push Not at h2
    have o₁ : t₀ ≤ t₁ := ht₀.2.trans ht₁'.1
    have o₂ : t₁ ≤ t₂ := ht₁'.2.trans ht₂'.1
    have o₃ : t₂ ≤ t₀ + L := by linarith [ht₀.1, ht₂'.2]
    have hd (a b : ℝ) (h : a ≤ b) : dist (z a) (z b) ≤ b - a := by
      have h1 := zlip.dist_le_mul a b
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        at h1
    have h3 := hd _ _ o₁
    have h4 := hd _ _ o₂
    have h5 := hd _ _ o₃
    rw [zper t₀] at h5
    obtain ⟨x₁, x₂, x₃⟩ := T.triangle (le_antisymm h2.1 (zin _ _)) (le_antisymm h2.2 (zin _ _))
      c₁ c₂ (by linarith)
    obtain ⟨a, ha⟩ := T.eq_shift R.ray hz hvis ⟨t₀, t₁, t₂, o₁, o₂, o₃, x₁, x₂, x₃⟩
    exact ⟨0, ⟨le_rfl, hS₁.1⟩, a, by rw [E.zero]; exact ha⟩

/-- A ray that visits the corners of the least triangle in order starts, after a time shift, at the
foot. -/
theorem MirrorTriangle.exists_start {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v i j k l A B P Q κ L) (hy : y ∈ rays v L)
    (hvis : OrderedVisits y L (A, P, Q)) :
    ∃ a, timeShift y a ∈ rays v L ∧ timeShift y a 0 = A ∧ timeShift y a (dist A P) = P ∧
      timeShift y a (dist A P + dist P Q) = Q := by
  obtain ⟨a, t, t', h01, h12, -, ha, hp, hq, arc₁, arc₂, -⟩ :=
    metricTrianglePath_of_lipschitz (PeriodicRay.periodic hy) (lipschitz_of_periodicRay hy) hvis
      T.perimeter
  change y a = A at ha
  change y t = P at hp
  change y t' = Q at hq
  have e₁ : dist A P = t - a := by
    have h1 := (arc₁ t ⟨h01, le_rfl⟩).2.1
    rw [hp] at h1
    exact h1
  have e₂ : dist P Q = t' - t := by
    have h1 := (arc₂ t' ⟨h12, le_rfl⟩).2.1
    rw [hq] at h1
    exact h1
  refine ⟨a, periodicRay_shiftPath hy a, by rw [timeShift_apply, zero_add, ha],
    by rw [timeShift_apply, e₁, sub_add_cancel, hp], ?_⟩
  rw [timeShift_apply, e₁, e₂, ← hq]
  congr 1
  ring

/-- A ray that visits the corners of the least triangle in order meets two faces at once only at
the foot. -/
theorem MirrorTriangle.eq_foot {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v i j k l A B P Q κ L) (hy : y ∈ rays v L)
    (hvis : OrderedVisits y L (A, P, Q)) {u : ℝ} {n₁ n₂ : Face} (hne : n₁ ≠ n₂)
    (h₁ : bary v n₁ (y u) = 0) (h₂ : bary v n₂ (y u) = 0) : y u = A := by
  obtain ⟨a, ha, x₀, x₁, x₂⟩ := T.exists_start hy hvis
  have R := T.endRay ha x₀ x₁ x₂
  have hL := T.pos
  have hper := PeriodicRay.periodic ha
  set t := toIcoMod hL 0 (u - a) with ht
  have hmem := toIcoMod_mem_Ico hL 0 (u - a)
  rw [zero_add, ← ht] at hmem
  have hyt : timeShift y a t = y u := by
    rw [ht, toIcoMod, hper.sub_zsmul_eq, timeShift_apply, sub_add_cancel]
  rw [← hyt] at h₁ h₂ ⊢
  rcases hmem.1.eq_or_lt with h0 | h0
  · rw [← h0, x₀]
  exfalso
  rcases le_or_gt t (dist A P) with h | h
  · obtain ⟨g₁, g₂, g₃⟩ := R.first t ⟨h0, h.trans_lt R.d_lt⟩
    have key (n : Face) (hn : bary v n (timeShift y a t) = 0) : n = k := by
      rcases T.cover n with rfl | rfl | rfl | rfl
      · exact absurd hn g₁.ne'
      · exact absurd hn g₂.ne'
      · rfl
      · exact absurd hn g₃.ne'
    exact hne ((key n₁ h₁).trans (key n₂ h₂).symm)
  · obtain ⟨g₁, g₂, g₃⟩ := R.second t ⟨h, hmem.2⟩
    have key (n : Face) (hn : bary v n (timeShift y a t) = 0) : n = l := by
      rcases T.cover n with rfl | rfl | rfl | rfl
      · exact absurd hn g₁.ne'
      · exact absurd hn g₂.ne'
      · exact absurd hn g₃.ne'
      · rfl
    exact hne ((key n₁ h₁).trans (key n₂ h₂).symm)

/-- **The one sided chart at the ray of an optical row.** -/
theorem MirrorTriangle.exists_bandChart {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v i j k l A B P Q κ L) (hopt : OpticalAngle v i j A B)
    (hy : y ∈ rays v L) (hvis : OrderedVisits y L (A, P, Q)) :
    ∃ cb, BandChart (rays v L) (Ico 0 1) y cb := by
  obtain ⟨D, hf, hν, hgi, hgj, ni, nj, hα, haa, hbb, hab, hae, hbe, hee⟩ :=
    exists_edgeWedge T.independent T.ne_ij T.A_i T.A_j
  subst hf
  obtain ⟨g, g', ψ, φ, χ, ρ, h, h', σ, m, F⟩ :=
    T.exists_endFrame hopt D rfl hν hgi hgj ni nj hα haa hbb hab hae hbe hee
  have hop : Real.pi / D.ν = dihedral v i j := by rw [hν, div_div_cancel₀ Real.pi_ne_zero]
  have H : D.Walls i j :=
    { aa := haa
      bb := hbb
      ab := hab
      ae := hae
      be := hbe
      ee := hee
      opening := by rw [hop]; exact hα
      normal_i := hgi
      normal_j := by rw [hop]; exact hgj
      pos_i := ni
      pos_j := nj
      foot_i := T.A_i
      foot_j := T.A_j }
  obtain ⟨a, ha, x₀, x₁, x₂⟩ := T.exists_start hy hvis
  have shift_mem (z : Path) (hz : z ∈ rays v L) (b : ℝ) : timeShift z b ∈ rays v L :=
    periodicRay_shiftPath hz b
  have R := T.endRay ha x₀ x₁ x₂
  have hvis' : OrderedVisits (timeShift y a) L (D.foot, P, Q) := by
    refine ⟨0, dist D.foot P, dist D.foot P + dist P Q, dist_nonneg,
      le_add_of_nonneg_right dist_nonneg, ?_, x₀, x₁, x₂⟩
    linarith [T.perimeter, dist_nonneg (x := Q) (y := D.foot)]
  obtain ⟨δ, η, b, S, cf, E, hb, hd, hc, hoff⟩ := F.exists_endBand H T.independent T.cover R
  obtain ⟨S', hS', inj⟩ := E.injective H F
  have sub : Ico 0 S' ⊆ Ico 0 S := Ico_subset_Ico_right hS'.2
  obtain ⟨cb, hcb⟩ := exists_bandChart_of_end (R := rays v L) T.pos hS'.1
    ((E.continuousOn F).mono sub) E.zero (fun s hs => E.ray s (sub hs))
    (fun s hs => PeriodicRay.periodic (E.ray s (sub hs)))
    (fun s hs t ht ⟨u, hu⟩ => inj s hs t ht u fun x => by rw [← hu, timeShift_apply])
    (fun S₁ hS₁ => E.eventually_member F H T (fun n => by rw [hν]; exact T.active n) R hvis' hb hd
      hc hoff S₁ ⟨hS₁.1, hS₁.2.trans hS'.2⟩)
  exact ⟨_, hcb.unshift shift_mem⟩

end HearingTetrahedra.Wave.OrbitCover
