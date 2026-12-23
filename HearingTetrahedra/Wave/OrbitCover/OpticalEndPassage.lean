import HearingTetrahedra.Wave.OrbitCover.OpticalEndPath
import HearingTetrahedra.Wave.OrbitCover.OpticalEndTurn

/-!
# The rays that pass around the active edge

A periodic ray that passes around the active edge and is reflected once at each mirror has the
directions of the ray of the row, and it is displaced along the glide band. Around the edge its
azimuth is that of the displaced line, folded into the wedge.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace ComplexConjugate Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {D : EdgeWedge v (edgeRegion v i j)} {p q g g' : Point}
  {ψ φ χ ρ h h' σ L : ℝ} {m : ℤ}

/-- A ray that passes around the edge between the times `-δ` and `δ`, and touches the first
mirror between `δ` and `b` and the second mirror between `b` and `L - δ`. -/
structure PassingRay (v : Tet) (i j k l : Face) (L δ b : ℝ) (z : Path) (Γ : ℝ → Phase v) :
    Prop where
  /-- The curve of phase points is normalized. -/
  normalized : Normalized v Γ
  /-- The curve is periodic. -/
  covariant : Covariant Γ L
  /-- The curve lies over the path. -/
  space_eq : ∀ u, space (Γ u) = z u
  /-- The half width of the edge window. -/
  δ_pos : 0 < δ
  /-- The ray does not meet the edge. -/
  off_edge : ∀ t ∈ Icc (-δ) δ, z t ∈ edgeRegion v i j
  /-- During the first mirror window only the face `k` can be touched. -/
  first : ∀ t ∈ Icc δ b, 0 < bary v i (z t) ∧ 0 < bary v j (z t) ∧ 0 < bary v l (z t)
  /-- During the second mirror window only the face `l` can be touched. -/
  second : ∀ t ∈ Icc b (L - δ), 0 < bary v i (z t) ∧ 0 < bary v j (z t) ∧ 0 < bary v k (z t)
  /-- The face `k` is touched. -/
  touch_k : ∃ t ∈ Icc δ b, bary v k (z t) = 0
  /-- The face `l` is touched. -/
  touch_l : ∃ t ∈ Icc b (L - δ), bary v l (z t) = 0

namespace PassingRay

variable {δ b : ℝ} {z : Path} {Γ : ℝ → Phase v} (Z : PassingRay v i j k l L δ b z Γ)

include Z

/-- The two mirrors carry the ray after the passage of the edge to the ray before it. -/
theorem return_eq (hv : AffineIndependent ℝ v)
    (hcover : ∀ n : Face, n = i ∨ n = j ∨ n = k ∨ n = l) (hkj : k ≠ i ∧ k ≠ j)
    (hlj : l ≠ i ∧ l ≠ j) :
    reflectDir v l (reflectDir v k (momentum Γ δ)) = momentum Γ (-δ) ∧
      z (-δ) = reflectFace v l (reflectFace v k (z δ)) + (L - 2 * δ) • momentum Γ (-δ) ∧
        z (L - δ) = z (-δ) ∧ momentum Γ (L - δ) = momentum Γ (-δ) := by
  obtain ⟨c₁, hc₁, h₁⟩ := Z.touch_k
  obtain ⟨c₂, hc₂, h₂⟩ := Z.touch_l
  have hδ := Z.δ_pos
  have hs := Z.space_eq
  have hle : -δ ≤ δ := by linarith
  have b₁ : δ ≤ b := hc₁.1.trans hc₁.2
  have b₂ : b ≤ L - δ := hc₂.1.trans hc₂.2
  have hper : z (L - δ) = z (-δ) := by
    have h1 : CompressedRays.D L (Γ (-δ)) = Γ (L - δ) := by
      rw [← Z.covariant]
      congr 1
      ring
    rw [← hs, ← hs, ← h1]
    exact Quotient.inductionOn (Γ (-δ)) fun _ => rfl
  have p₀ := (Z.off_edge δ (right_mem_Icc.mpr hle)).2 k hkj.1 hkj.2
  have p₀' := (Z.off_edge (-δ) (left_mem_Icc.mpr hle)).2 l hlj.1 hlj.2
  have p₁ := Z.first b (right_mem_Icc.mpr b₁)
  have p₂ := Z.second b (left_mem_Icc.mpr b₂)
  have p₂' := Z.second (L - δ) (right_mem_Icc.mpr b₂)
  rw [hper] at p₂'
  obtain ⟨m₁, m₂⟩ := mirror_passage Z.normalized (grad_ne_zero hv k) hc₁ (fun t ht n hn => by
      rw [hs]
      rcases hcover n with h | h | h | h <;> rw [h]
      · exact (Z.first t ht).1
      · exact (Z.first t ht).2.1
      · exact absurd h hn
      · exact (Z.first t ht).2.2) (by rw [hs]; exact p₀) (by rw [hs]; exact p₂.2.2)
    (by rw [hs, h₁])
  obtain ⟨m₃, m₄⟩ := mirror_passage Z.normalized (grad_ne_zero hv l) hc₂ (fun t ht n hn => by
      rw [hs]
      rcases hcover n with h | h | h | h <;> rw [h]
      · exact (Z.second t ht).1
      · exact (Z.second t ht).2.1
      · exact (Z.second t ht).2.2
      · exact absurd h hn) (by rw [hs]; exact p₁.2.2) (by rw [hs, hper]; exact p₀')
    (by rw [hs, h₂])
  have m₅ : momentum Γ (L - δ) = momentum Γ (-δ) := by
    rw [← momentum_add_period Z.covariant (u := -δ)]
    · congr 1
      ring
    · intro n
      rw [hs]
      rcases hcover n with h | h | h | h <;> rw [h]
      · exact p₂'.1
      · exact p₂'.2.1
      · exact p₂'.2.2
      · exact p₀'
  rw [m₅, m₁] at m₃
  rw [hs, hs, hper, m₁] at m₄
  rw [hs, hs] at m₂
  rw [m₂, reflectFace_add, reflectDir_smul, reflectFace_add k, reflectFace_add l,
    reflectDir_smul, reflectDir_smul, ← m₃, add_assoc, ← add_smul] at m₄
  refine ⟨m₃.symm, m₄.trans ?_, hper, m₅⟩
  congr 2
  ring

end PassingRay

namespace EndFrame

variable (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m)

include F

/-- The transverse speed and the component along the edge. -/
theorem speed_sq : (σ * ρ) ^ 2 = 1 - ⟪p, D.e⟫ ^ 2 := by
  have h1 := D.inner_planar p p
  rw [F.norm_p, F.planar_p, map_neg, neg_mul_neg, map_mul, Complex.conj_ofReal, conj_direction]
    at h1
  have h2 : (ρ : ℂ) * direction (-ψ) * (ρ * direction ψ) = ((ρ ^ 2 : ℝ) : ℂ) := by
    have h3 : direction (-ψ) * direction ψ = 1 := by
      rw [← direction_add, neg_add_cancel, direction]
      simp
    push_cast
    linear_combination (ρ : ℂ) ^ 2 * h3
  rw [h2, Complex.ofReal_re] at h1
  rw [mul_pow, pow_two σ, F.sign_sq]
  linarith

/-- The radial and the angular momentum on a displaced line. -/
theorem line_momenta (s t : ℝ) :
    ⟪s • g + t • p, D.a⟫ * ⟪p, D.a⟫ + ⟪s • g + t • p, D.b⟫ * ⟪p, D.b⟫ =
        (s * h' + t * (σ * ρ)) * (σ * ρ) ∧
      ⟪s • g + t • p, D.a⟫ * ⟪p, D.b⟫ - ⟪s • g + t • p, D.b⟫ * ⟪p, D.a⟫ =
        s * h * (σ * ρ) := by
  have hp : D.planar p = ((σ * ρ : ℝ) : ℂ) * Complex.I * direction χ := by
    have h1 := wedgeLine_mul (D := D) (p := p) (g := g) (χ := χ) 0 1
    rw [F.wedgeLine_eq, zero_smul, zero_add, one_smul] at h1
    rw [← h1]
    push_cast
    ring
  have key : conj (D.planar (s • g + t • p)) * D.planar p =
      conj (wedgeLine D p g χ s t) * (((σ * ρ : ℝ) : ℂ) * Complex.I) := by
    have h2 : conj (direction χ) * direction χ = 1 := by
      rw [conj_direction, ← direction_add, neg_add_cancel, direction]
      simp
    rw [← wedgeLine_mul (D := D) (p := p) (g := g) (χ := χ) s t, hp, map_mul]
    linear_combination conj (wedgeLine D p g χ s t) * (((σ * ρ : ℝ) : ℂ) * Complex.I) * h2
  have hr := congrArg Complex.re key
  have hi := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, F.wedgeLine_re, F.wedgeLine_im] at hr hi
  simp only [EdgeWedge.planar] at hr hi
  constructor <;> linarith

/-- The squared distance of a displaced line from the edge. -/
theorem line_distSq (s t : ℝ) :
    ⟪s • g + t • p, D.a⟫ ^ 2 + ⟪s • g + t • p, D.b⟫ ^ 2 =
      (s * h) ^ 2 + (s * h' + t * (σ * ρ)) ^ 2 := by
  have h1 : ‖wedgeLine D p g χ s t‖ = ‖D.planar (s • g + t • p)‖ := by
    rw [wedgeLine, norm_mul, Complex.norm_conj, norm_direction, mul_one]
  have h2 := congrArg (fun x : ℝ => x ^ 2) h1
  simp only [Complex.sq_norm, Complex.normSq_apply, F.wedgeLine_re, F.wedgeLine_im] at h2
  simp only [EdgeWedge.planar] at h2
  linarith

/-- **The displacement of a passing ray.** The ray has the directions of the ray of the row, and
between the mirrors and the edge it is displaced along the band. -/
theorem displacement (hv : AffineIndependent ℝ v)
    (hcover : ∀ n : Face, n = i ∨ n = j ∨ n = k ∨ n = l) (hkj : k ≠ i ∧ k ≠ j)
    (hlj : l ≠ i ∧ l ≠ j) {δ b : ℝ} {z : Path} {Γ : ℝ → Phase v}
    (Z : PassingRay v i j k l L δ b z Γ) {s r : ℝ} (hs' : s = ⟪z (-δ) - D.foot + δ • p, g⟫)
    (hr' : r = ⟪z (-δ) - D.foot + δ • p, p⟫) :
    momentum Γ (-δ) = p ∧ momentum Γ δ = q ∧ z (-δ) = D.foot + s • g + (r - δ) • p ∧
      along D.ang Γ (-δ) = s * h * (σ * ρ) ∧
      ∀ t ∈ Icc (-δ) δ,
        D.distSq (z t) = (s * h) ^ 2 + (s * h' + (t + r) * (σ * ρ)) ^ 2 ∧
          ⟪z t - D.foot, D.e⟫ = s * ⟪g, D.e⟫ + (t + r) * ⟪p, D.e⟫ := by
  obtain ⟨m₃, m₄, -, -⟩ := Z.return_eq hv hcover hkj hlj
  have hδ := Z.δ_pos
  have hs := Z.space_eq
  have hΓ := Z.normalized
  have hW := Z.off_edge
  have hk := grad_ne_zero hv k
  have hl := grad_ne_zero hv l
  have hle : -δ ≤ δ := by linarith
  obtain ⟨f, -, -⟩ := D.passage_path hΓ hs hδ hW
  obtain ⟨-, r₁, e₁, g₁, -⟩ := f δ (right_mem_Icc.mpr hle)
  obtain ⟨R, r₂, e₂, g₂, K⟩ := f (-δ) (left_mem_Icc.mpr hle)
  change ⟪momentum Γ δ, D.e⟫ = _ at e₁
  change ⟪momentum Γ (-δ), D.e⟫ = _ at e₂
  have eang (t : ℝ) : along D.ang Γ t = ⟪z t - D.foot, D.a⟫ * ⟪momentum Γ t, D.b⟫ -
      ⟪z t - D.foot, D.b⟫ * ⟪momentum Γ t, D.a⟫ := by
    rw [along, EdgeWedge.ang, lift_space, hs, momentum]
  have erad (t : ℝ) : along D.radial Γ t = ⟪z t - D.foot, D.a⟫ * ⟪momentum Γ t, D.a⟫ +
      ⟪z t - D.foot, D.b⟫ * ⟪momentum Γ t, D.b⟫ := by
    rw [along, EdgeWedge.radial, lift_space, hs, momentum]
  rw [erad] at r₁ r₂
  rw [eang] at K
  have hnorm := D.norm_sq (momentum Γ (-δ))
  rw [norm_momentum hΓ, one_pow, e₂] at hnorm
  have hpos : 0 < D.distSq (z (-δ)) := by
    apply D.distSq_pos' _ (hW _ (left_mem_Icc.mpr hle))
    rw [← hs, ← lift_space]
    exact (lift (Γ _)).property.1
  set π₀ := ⟪(lift (Γ 0)).val.2.1, D.e⟫
  have hcurv : D.curvature δ z = 1 - π₀ ^ 2 := by
    apply mul_left_cancel₀ hpos.ne'
    have h1 : D.distSq (z (-δ)) * (1 - π₀ ^ 2) =
        (⟪z (-δ) - D.foot, D.a⟫ * ⟪momentum Γ (-δ), D.b⟫ -
          ⟪z (-δ) - D.foot, D.b⟫ * ⟪momentum Γ (-δ), D.a⟫) ^ 2 +
        (⟪z (-δ) - D.foot, D.a⟫ * ⟪momentum Γ (-δ), D.a⟫ +
          ⟪z (-δ) - D.foot, D.b⟫ * ⟪momentum Γ (-δ), D.b⟫) ^ 2 := by
      rw [EdgeWedge.distSq]
      linear_combination (⟪z (-δ) - D.foot, D.a⟫ ^ 2 + ⟪z (-δ) - D.foot, D.b⟫ ^ 2) * hnorm
    rw [h1, K, r₂, R, EdgeWedge.momentumSq]
    ring
  -- the direction of the arrival
  have M_inner (x y : Point) : ⟪reflectDir v l (reflectDir v k x), reflectDir v l
      (reflectDir v k y)⟫ = ⟪x, y⟫ := by rw [inner_reflectDir hl, inner_reflectDir hk]
  have disp : z (-δ) - D.foot = reflectDir v l (reflectDir v k (z δ - D.foot)) - L • p +
      (L - 2 * δ) • momentum Γ (-δ) := by
    have h1 : z δ = D.foot + (z δ - D.foot) := by abel
    rw [h1, reflectFace_add, reflectFace_add, F.return_foot] at m₄
    rw [sub_eq_iff_eq_add]
    nth_rw 1 [m₄]
    abel
  have rad3 : ⟪z δ - D.foot, momentum Γ δ⟫ =
      ⟪z (-δ) - D.foot, momentum Γ (-δ)⟫ + 2 * δ := by
    rw [D.inner_eq, D.inner_eq (z (-δ) - D.foot), r₁, r₂, g₁, g₂, e₁, e₂, hcurv]
    ring
  have hL : L ≠ 0 := by
    obtain ⟨c₁, hc₁, -⟩ := Z.touch_k
    obtain ⟨c₂, hc₂, -⟩ := Z.touch_l
    have h1 : 0 < L := by linarith [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
    exact h1.ne'
  have hpm : ⟪p, momentum Γ (-δ)⟫ = 1 := by
    have h1 := congrArg (fun x => ⟪x, momentum Γ (-δ)⟫) disp
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h1
    have h2 : ⟪reflectDir v l (reflectDir v k (z δ - D.foot)), momentum Γ (-δ)⟫ =
        ⟪z δ - D.foot, momentum Γ δ⟫ := by
      nth_rw 1 [← m₃]
      exact M_inner _ _
    have h3 : ⟪momentum Γ (-δ), momentum Γ (-δ)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_momentum hΓ, one_pow]
    rw [h2, rad3, h3, inner_sub_left] at h1
    have h4 : L * ⟪p, momentum Γ (-δ)⟫ = L * 1 := by linarith
    exact mul_left_cancel₀ hL h4
  have hpin : momentum Γ (-δ) = p := by
    have h1 : ⟪p - momentum Γ (-δ), p - momentum Γ (-δ)⟫ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, F.norm_p, hpm,
        real_inner_comm p, hpm, real_inner_self_eq_norm_sq, norm_momentum hΓ]
      ring
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h1)).symm
  have hqout : momentum Γ δ = q := by
    have h1 := m₃.trans (hpin.trans F.return_q.symm)
    have h2 := congrArg (fun x => reflectDir v k (reflectDir v l x)) h1
    simp only [reflectDir_reflectDir hl, reflectDir_reflectDir hk] at h2
    exact h2
  -- the displacement
  set w := z (-δ) - D.foot + δ • p with hw
  have hπ : π₀ = ⟪p, D.e⟫ := by rw [← e₂, hpin]
  have hspan : w = r • p + s • g := by
    rw [hr', hs']
    refine F.span w ?_
    have h1 : w = reflectDir v l (reflectDir v k (z δ - D.foot)) - δ • p := by
      rw [hw, disp, hpin]
      module
    have h2 : ⟪p, reflectDir v l (reflectDir v k D.e)⟫ = ⟪q, D.e⟫ := by
      nth_rw 1 [← F.return_q]
      exact M_inner _ _
    nth_rw 1 [h1]
    rw [inner_sub_left, M_inner, real_inner_smul_left, h2, hw, inner_add_left,
      real_inner_smul_left, g₁, g₂, hπ, F.edge_q]
    ring
  have hz : z (-δ) - D.foot = s • g + (r - δ) • p := by
    have h1 : z (-δ) - D.foot = w - δ • p := by rw [hw]; abel
    rw [h1, hspan]
    module
  refine ⟨hpin, hqout, by rw [add_assoc, ← hz]; abel, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · rw [eang, hpin, hz]
    exact (F.line_momenta s (r - δ)).2
  · have h1 := (f t ht).1
    have h2 := F.line_distSq s (r - δ)
    have h3 := (F.line_momenta s (r - δ)).1
    rw [← hz] at h2 h3
    rw [hpin] at r₂
    rw [r₂] at h3
    change D.distSq (z (-δ)) = _ at h2
    rw [R] at h2
    have h4 := F.speed_sq
    rw [← hπ, ← hcurv] at h4
    rw [h1]
    linear_combination h2 + 2 * (t + δ) * h3 - (t + δ) ^ 2 * h4
  · have h1 := (f t ht).2.2.2.1
    have h2 := congrArg (fun x => ⟪x, D.e⟫) hz
    simp only [inner_add_left, real_inner_smul_left] at h2
    rw [g₂] at h2
    rw [h1]
    rw [hπ] at h2 ⊢
    linarith

/-- **The azimuth of a passing ray.** Along the displaced line the azimuth, seen from the side
on which the line passes the edge, gives the cosine of the scaled azimuth of the ray. -/
theorem cosine_line (hv : AffineIndependent ℝ v)
    (hcover : ∀ n : Face, n = i ∨ n = j ∨ n = k ∨ n = l) (hkj : k ≠ i ∧ k ≠ j)
    (hlj : l ≠ i ∧ l ≠ j) {δ b : ℝ} {z : Path} {Γ : ℝ → Phase v}
    (Z : PassingRay v i j k l L δ b z Γ) {s r : ℝ} (hs' : s = ⟪z (-δ) - D.foot + δ • p, g⟫)
    (hr' : r = ⟪z (-δ) - D.foot + δ • p, p⟫) {τ ω : ℝ} (hτ : τ * τ = 1) (hτs : 0 < τ * s)
    (hω : direction ω = τ)
    (h0 : (τ * wedgeLine D p g χ s (-δ + r)).arg + (χ + ω) ∈ Ioc (-Real.pi) Real.pi) :
    ∀ t ∈ Icc (-δ) δ, D.cosine (z t) =
      Real.cos (D.ν * ((τ * wedgeLine D p g χ s (t + r)).arg + (χ + ω))) := by
  obtain ⟨-, -, hz, hang, f⟩ := F.displacement hv hcover hkj hlj Z hs' hr'
  have hh := F.side
  have hs0 : s ≠ 0 := fun h => by rw [h, mul_zero] at hτs; exact hτs.false
  have re (t : ℝ) : (τ * wedgeLine D p g χ s t).re = τ * s * h := by
    rw [Complex.re_ofReal_mul, F.wedgeLine_re]
    ring
  have im (t : ℝ) : (τ * wedgeLine D p g χ s t).im = τ * (s * h' + t * (σ * ρ)) := by
    rw [Complex.im_ofReal_mul, F.wedgeLine_im]
  have hx : 0 < τ * s * h := mul_pos hτs hh
  have harg (t : ℝ) : (τ * wedgeLine D p g χ s t).arg =
      Real.arctan (τ * (s * h' + t * (σ * ρ)) / (τ * s * h)) := by
    have h1 : |(τ * wedgeLine D p g χ s t).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [re]; exact hx))
    rw [← re t, ← im t, ← Complex.tan_arg, Real.arctan_tan (abs_lt.mp h1).1 (abs_lt.mp h1).2]
  have hder (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivAt (fun t => (τ * wedgeLine D p g χ s (t + r)).arg + (χ + ω))
        (along D.ang Γ (-δ) / D.distSq (z t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => τ * (s * h' + (t + r) * (σ * ρ)) / (τ * s * h))
        (τ * (σ * ρ) / (τ * s * h)) t := by
      have h2 := (((((hasDerivAt_id t).add_const r).mul_const (σ * ρ)).const_add (s * h')).const_mul
        τ).div_const (τ * s * h)
      rw [one_mul] at h2
      exact h2
    simp only [harg]
    refine (h1.arctan.add_const (χ + ω)).congr_deriv ?_
    rw [hang, (f t ht).1]
    set Y := s * h' + (t + r) * (σ * ρ)
    have hτ0 : τ ≠ 0 := fun h => by rw [h, zero_mul] at hτ; exact zero_ne_one hτ
    have hsum : (s * h) ^ 2 + Y ^ 2 ≠ 0 := by
      have h3 : s * h ≠ 0 := mul_ne_zero hs0 hh.ne'
      positivity
    have h4 : 1 + (τ * Y / (τ * s * h)) ^ 2 = ((s * h) ^ 2 + Y ^ 2) / (s * h) ^ 2 := by
      have h5 : τ * Y / (τ * s * h) = Y / (s * h) := by
        rw [mul_assoc, mul_div_mul_left _ _ hτ0]
      have h6 := mul_ne_zero hs0 hh.ne'
      rw [h5, div_pow, eq_div_iff (pow_ne_zero 2 h6), add_mul, one_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 h6)]
    have h7 : τ * (σ * ρ) / (τ * s * h) = σ * ρ / (s * h) := by
      rw [mul_assoc τ s h, mul_div_mul_left _ _ hτ0]
    rw [h4, h7]
    field_simp
  have hstart : (τ * wedgeLine D p g χ s (-δ + r)).arg + (χ + ω) = (D.pos (z (-δ))).arg := by
    have h1 : D.pos (z (-δ)) = D.planar (s • g + (-δ + r) • p) := by
      rw [hz, EdgeWedge.pos, EdgeWedge.planar]
      have h2 : D.foot + s • g + (r - δ) • p - D.foot = s • g + (-δ + r) • p := by module
      rw [h2]
    have h2 : D.planar (s • g + (-δ + r) • p) =
        τ * wedgeLine D p g χ s (-δ + r) * direction (χ + ω) := by
      have h3 : (τ : ℂ) * τ = 1 := by exact_mod_cast hτ
      rw [direction_add, hω, ← wedgeLine_mul]
      linear_combination -(wedgeLine D p g χ s (-δ + r) * direction χ) * h3
    have h3 : ‖(τ : ℂ) * wedgeLine D p g χ s (-δ + r)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h4
      have h5 := re (-δ + r)
      rw [h4, Complex.zero_re] at h5
      exact hx.ne h5
    rw [h1, h2]
    nth_rw 2 [← norm_mul_direction (τ * wedgeLine D p g χ s (-δ + r))]
    rw [mul_assoc, ← direction_add, Complex.arg_real_mul _
      ((norm_nonneg _).lt_of_ne h3.symm), direction, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr]
    rw [two_mul, neg_add_cancel_left]
    exact h0
  exact D.cosine_eq_of_turn Z.normalized Z.space_eq Z.δ_pos Z.off_edge
    (by
      rw [hang]
      exact mul_ne_zero (mul_ne_zero hs0 hh.ne') F.speed_ne) hder hstart

/-- **A ray on the side of the turn is the folded line.** -/
theorem eq_edgePiece (H : D.Walls i j) (hv : AffineIndependent ℝ v)
    (hcover : ∀ n : Face, n = i ∨ n = j ∨ n = k ∨ n = l) (hkj : k ≠ i ∧ k ≠ j)
    (hlj : l ≠ i ∧ l ≠ j) {δ b : ℝ} {z : Path} {Γ : ℝ → Phase v}
    (Z : PassingRay v i j k l L δ b z Γ) {s r : ℝ} (hs' : s = ⟪z (-δ) - D.foot + δ • p, g⟫)
    (hr' : r = ⟪z (-δ) - D.foot + δ • p, p⟫) (hs0 : 0 < s)
    (h0 : (wedgeLine D p g χ s (-δ + r)).arg + χ ∈ Ioc (-Real.pi) Real.pi) :
    ∀ t ∈ Icc (-δ) δ, z t = edgePiece D p g χ s (t + r) := by
  intro t ht
  have h1 := F.cosine_line hv hcover hkj hlj Z hs' hr' (τ := 1) (ω := 0) (one_mul 1)
    (by rwa [one_mul]) (by rw [direction]; simp)
    (by rwa [Complex.ofReal_one, one_mul, add_zero]) t ht
  rw [Complex.ofReal_one, one_mul, add_zero] at h1
  obtain ⟨-, -, -, -, f⟩ := F.displacement hv hcover hkj hlj Z hs' hr'
  obtain ⟨f₁, f₂⟩ := f t ht
  have hin : Inside v (z t) := by
    rw [← Z.space_eq, ← lift_space]
    exact (lift (Γ t)).property.1
  have hd : D.planar (z t - D.foot) = D.pos (z t) := rfl
  have hne : D.pos (z t) ≠ 0 := Complex.slitPlane_ne_zero (D.slit _ hin (Z.off_edge t ht))
  have haz : (D.pos (z t)).arg ∈ Icc 0 (Real.pi / D.ν) := by
    have b₁ := hin i
    have b₂ := hin j
    rw [H.bary_i, hd] at b₁
    rw [H.bary_j, hd] at b₂
    exact azimuth_mem H.opening hne (nonneg_of_mul_nonneg_right b₁ H.pos_i)
      (nonneg_of_mul_nonneg_right b₂ H.pos_j)
  have hnorm : ‖D.pos (z t)‖ = ‖wedgeLine D p g χ s (t + r)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, F.wedgeLine_re, F.wedgeLine_im]
    rw [EdgeWedge.distSq] at f₁
    simp only [EdgeWedge.pos]
    linarith
  have hpos : D.pos (z t) = foldPoint D.ν χ (wedgeLine D p g χ s (t + r)) := by
    rw [foldPoint, ← eq_foldAngle D.ν_pos haz h1, ← hnorm, norm_mul_direction]
  obtain ⟨h2, h3⟩ := H.place (foldPoint D.ν χ (wedgeLine D p g χ s (t + r)))
    (s * ⟪g, D.e⟫ + (t + r) * ⟪p, D.e⟫)
  have h4 := D.ext_planar (hpos.trans h2.symm) (f₂.trans h3.symm)
  rw [edgePiece, ← h4]
  abel

end EndFrame

end HearingTetrahedra.Wave.OrbitCover
