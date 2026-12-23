import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.WedgeKernel.TraceBoundRegular
import HearingTetrahedra.Wave.RowEvaluation.LinkPath
import HearingTetrahedra.Wave.RowEvaluation.RetracedRay
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFront
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkRay
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkCarriers
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkFrame
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkOddFront
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkSectionLimit

/-!
# The read of one direction of the ray of a planar row

The ray starts shortly before the first corner of the triangle on the incoming side. Its first
gap passes the active edge, with the odd modes of the doubled wedge; the later gaps are those of
the face ray; the last mark is the base point. The front of the odd modes, the explicit section
chart and the uniqueness of the critical direction give the trace of the doubled chain, and half
of it is the trace of the chain of the local models.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.FirstActive PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {a b c d : Face} {X Y Z : Point} {L : ℝ}
  {e : Point ≃ᵃⁱ[ℝ] Point} {Q σ : ℝ} {u u₁ w : Point} {l₁ l₂ l₃ : ℝ}

/-- The opening at the active edge of a triangle with two right openings is acute. -/
theorem PlanarTriangle.acute (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃) :
    dihedral v a b < Real.pi / 2 := by
  have hv := T.independent
  have ne (m : Face) : 0 < ‖grad v m‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
  have right (m : Face) (hm : dihedral v a m = Real.pi / 2) : ⟪grad v a, grad v m⟫ = 0 := by
    have h' := cos_dihedral_grad hv a m
    rw [hm, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · exact neg_eq_zero.mp h'
    · exact absurd h' (mul_pos (ne a) (ne m)).ne'
  have sum : grad v a + grad v b + grad v c + grad v d = 0 := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := T.four
    have huniv : (Finset.univ : Finset Face) = {a, b, c, d} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simpa using hcd), Finset.card_singleton,
        Fintype.card_fin]
    have hs := FourFacePaths.grad_sum v
    rw [huniv, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simpa using hcd),
      Finset.sum_singleton] at hs
    rw [← hs]
    abel
  have pair : ⟪grad v a, grad v b⟫ = -(‖grad v a‖ ^ 2) := by
    have h1 := congrArg (fun w => ⟪grad v a, w⟫) sum
    simp only [inner_add_right, inner_zero_right, right c T.right_c, right d T.right_d,
      add_zero, real_inner_self_eq_norm_sq] at h1
    linarith
  have hcos : 0 < Real.cos (dihedral v a b) := by
    rw [cos_dihedral_grad hv, pair, neg_neg]
    exact div_pos (pow_pos (ne a) 2) (mul_pos (ne a) (ne b))
  have hmem := dihedral_mem_Ioo v hv a b T.four.ab
  by_contra hn
  exact absurd hcos (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hn)
    (by linarith [hmem.2, Real.pi_pos])))

/-- The order of the doubled wedge of a key is not an integer. -/
theorem sin_doubled_order_ne (K : Key) :
    Real.sin (Real.pi * (Real.pi / (2 * K.angle))) ≠ 0 := by
  intro hs
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
  rw [mul_comm Real.pi] at hm
  have h1 : (m : ℝ) = Real.pi / (2 * K.angle) := mul_right_cancel₀ Real.pi_ne_zero hm
  apply K.active (2 * m)
  push_cast
  rw [h1]
  have := K.anglePos.ne'
  field_simp

/-- The points of the three sides lie in the face of the ray. -/
theorem PlanarTriangle.bary_path (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃)
    {y : ℝ → Point} {x : ℝ} (s₁ : ∀ t ∈ Icc 0 l₁, y (x + t) = X + t • u)
    (s₂ : ∀ t ∈ Icc 0 l₂, y (x + l₁ + t) = Y + t • u₁)
    (s₃ : ∀ t ∈ Icc 0 (l₃ - x), y (x + l₁ + l₂ + t) = Z + t • w) {t : ℝ} (ht : x ≤ t)
    (htL : t ≤ L) : FourFacePaths.bary v a (y t) = 0 ∧ ⟪grad v a, w⟫ = 0 := by
  have Xa := T.X_bary.1
  have Ya := T.Y_bary.1
  have Za := T.Z_bary.1
  have flat (p q m : Point) (l : ℝ) (hl : 0 < l) (hp : FourFacePaths.bary v a p = 0)
      (hq : FourFacePaths.bary v a q = 0) (h : q = p + l • m) : ⟪grad v a, m⟫ = 0 := by
    have h1 := bary_sub v a q p
    rw [hp, hq, sub_zero, h, add_sub_cancel_left, inner_smul_right] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hl.ne'
  have along (p m : Point) (s : ℝ) (hp : FourFacePaths.bary v a p = 0) (hm : ⟪grad v a, m⟫ = 0) :
      FourFacePaths.bary v a (p + s • m) = 0 := by
    have h1 := bary_sub v a (p + s • m) p
    rwa [hp, sub_zero, add_sub_cancel_left, inner_smul_right, hm, mul_zero] at h1
  have hu := flat X Y u l₁ T.pos₁ Xa Ya T.side₁
  have hu₁ := flat Y Z u₁ l₂ T.pos₂ Ya Za T.side₂
  have hw := flat Z X w l₃ T.pos₃ Za Xa T.side₃
  refine ⟨?_, hw⟩
  have hlen := T.length
  rcases le_total t (x + l₁) with h1 | h1
  · rw [show t = x + (t - x) by ring, s₁ _ ⟨by linarith, by linarith⟩]
    exact along X u _ Xa hu
  rcases le_total t (x + l₁ + l₂) with h2 | h2
  · rw [show t = x + l₁ + (t - x - l₁) by ring, s₂ _ ⟨by linarith, by linarith⟩]
    exact along Y u₁ _ Ya hu₁
  · rw [show t = x + l₁ + l₂ + (t - x - l₁ - l₂) by ring, s₃ _ ⟨by linarith, by linarith⟩]
    exact along Z w _ Za hw

/-- **The read of one direction of a planar ray.** For the ray of the triangle of a planar row,
with the base point shortly before the first corner, the Dirichlet trace near the orbit reads the
directed planar section, with marks that include two times on every side. -/
theorem planar_direction_read :
    ∀ (v : Fin 4 → Point) (_hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (L : ℝ) (_hL : 0 < L),
      firstActive v = (L : WithTop ℝ) →
      ∀ (a b c d : Face) (X Y Z : Point) (e : Point ≃ᵃⁱ[ℝ] Point) (Q σ : ℝ) (u u₁ w : Point)
        (l₁ l₂ l₃ : ℝ) (row : Row), PlanarRow row → dihedral v a b = row.key.angle →
        Q = row.key.Q → PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃ →
          ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ O : DirectedOrbit v L,
            O.dir = w → O.path 0 = X - x • w →
            (∀ t ∈ Icc 0 l₁, O.path (x + t) = X + t • u) →
            (∀ t ∈ Icc 0 l₂, O.path (x + l₁ + t) = Y + t • u₁) →
            (∀ t ∈ Icc 0 (l₃ - x), O.path (x + l₁ + l₂ + t) = Z + t • w) →
              ∃ (q : ℕ) (dl : Fin (q + 1) → ℝ), (∀ l, 0 < dl l) ∧ ∑ l, dl l < L ∧
                (∀ t ∈ ({2 * x, l₁, l₁ + 2 * x, l₁ + l₂, l₁ + l₂ + 2 * x} : Set ℝ),
                  ∃ l, lateTime L dl l = t) ∧
                  OrbitRead B O dl (planarDirectedSection row L) := by
  intro v hv _ B L hL _ a b c d X Y Z e Q σ u u₁ w l₁ l₂ l₃ row hp hβ hQ T
  obtain ⟨x₁, hx₁, _, _, h8, hgaps⟩ := T.exists_gaps
  refine ⟨x₁, hx₁, fun x hx hxx O hdir hbase s₁ s₂ s₃ => ?_⟩
  obtain ⟨μ, hμ, agree₁, agree₂, himg, τ, ⟨r, Wt, et, Wd, ed, gd, dl, pts, tail⟩, t1, t2, t3,
    t4, t5⟩ := hgaps x hx hxx O.path s₁ s₂ s₃
  -- there is a gap after the passage of the edge
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := by
    obtain ⟨j, _⟩ := tail.times _ t1
    exact ⟨r - 1, by have := j.pos; omega⟩
  have hx₃ : x < l₃ := by linarith
  -- the angle
  set β := dihedral v a b with hβdef
  have hβ2 : β ∈ Ioo 0 (Real.pi / 2) :=
    ⟨(dihedral_mem_Ioo v hv a b T.four.ab).1, T.acute⟩
  have hβπ : β ∈ Ioo 0 Real.pi := ⟨hβ2.1, hβ2.2.trans (by linarith [Real.pi_pos])⟩
  have hν : Real.sin (Real.pi * (Real.pi / (2 * β))) ≠ 0 := by
    rw [hβ]
    exact sin_doubled_order_ne row.key
  have hnu : Real.pi / β = row.key.nu := by rw [hβ, Key.nu]
  have regular : ModelsRegular := modelsRegular_of_wedge LocalModel.wedgeModesRegular
  -- the direction in coordinates
  have hQ0 : 0 < Q := T.Q_pos
  have had : σ ^ 2 + Q ^ 2 = 1 := T.unit
  have hσ2 : σ ^ 2 = 1 - row.key.Q ^ 2 := by rw [← hQ]; linarith
  have ha1 : σ ^ 2 < 1 := by nlinarith
  obtain ⟨T₀, hT₀e⟩ : ∃ z, z = (σ ^ 2 + 1) / 2 := ⟨_, rfl⟩
  have haT : σ ^ 2 < T₀ := by rw [hT₀e]; linarith
  have hT₀1 : T₀ < 1 := by rw [hT₀e]; linarith
  have hT₀0 : 0 < T₀ := lt_of_le_of_lt (sq_nonneg σ) haT
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow hT₀0 hT₀1
  obtain ⟨v₀, hv₀⟩ : ∃ z : Dir, z = ![σ, 0, 0] := ⟨_, rfl⟩
  have hsa : s (σ ^ 2) = Q := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg σ)]),
      show 1 - σ ^ 2 = Q ^ 2 by linear_combination -had, Real.sqrt_sq hQ0.le]
  -- coordinates of points
  have happ (p q : Point) (t : ℝ) : e (p + t • q) = e p + t • e.linearIsometryEquiv q := by
    rw [← map_smul]
    simpa [add_comm] using e.map_vadd p (t • q)
  have hX : e X = 0 := T.placement.foot
  have hfirst : e (X + x • u) = x • (!₂[Q, 0, σ] : Point) := by
    rw [happ, hX, zero_add, T.coords_u]
  have hback : e (X - x • w) = (-x) • (!₂[-Q, 0, σ] : Point) := by
    rw [sub_eq_add_neg, ← neg_smul, happ, hX, zero_add, T.coords_w]
  -- the path
  have hstart : pts 0 = X + x • u := by
    have h1 := tail.unfolds.start
    simpa using h1
  have hflat (t : ℝ) (ht : x ≤ t) (htL : t ≤ L) := T.bary_path (y := fun q => O.path q) s₁ s₂ s₃ ht htL
  have hwa : ⟪grad v a, w⟫ = 0 :=
    (hflat x le_rfl (by linarith [T.length, T.pos₁, T.pos₂, T.pos₃])).2
  -- the reflection in the face
  obtain ⟨coord, mirror⟩ := placement_mirror hv T.placement.grad_i T.placement.foot T.X_bary.1
  set S := faceReflection e with hSdef
  set H : Set Point := {z | 0 < FourFacePaths.bary v a z} with hHdef
  have hSe (z : Point) : e (S z) = negCoord 1 (e z) := by
    rw [hSdef, apply_faceReflection]
    ext j
    rw [flipCoord_apply, negCoord_apply]
  have hSm : (S : Point → Point) = faceMirror v a := by
    funext z
    exact e.injective ((hSe z).trans (mirror z).symm)
  have hH (z : Point) : z ∈ H ↔ 0 < e z 1 := by
    change 0 < FourFacePaths.bary v a z ↔ _
    rw [coord]
    exact mul_pos_iff_of_pos_left T.placement.pos_i
  have hfix (z : Point) (hz : FourFacePaths.bary v a z = 0) : S z = z := by
    rw [coord] at hz
    have h1 := (mul_eq_zero.mp hz).resolve_left T.placement.pos_i.ne'
    refine e.injective ?_
    rw [hSe]
    ext j
    rw [negCoord_apply]
    split_ifs with hj
    · rw [hj, h1, neg_zero]
    · rfl
  have hbasea : FourFacePaths.bary v a (X - x • w) = 0 := by
    have h1 := bary_sub v a (X - x • w) X
    rw [T.X_bary.1, sub_zero, sub_sub_cancel_left, inner_neg_right, inner_smul_right, hwa,
      mul_zero, neg_zero] at h1
    exact h1
  have hdirS : S.linearIsometryEquiv w = w := by
    have h1 := S.map_vsub (X - x • w) X
    rw [hfix _ hbasea, hfix _ T.X_bary.1, vsub_eq_sub, sub_sub_cancel_left, map_neg,
      map_smul, neg_inj] at h1
    exact smul_right_injective Point hx.ne' h1
  -- the frame
  set M := mirrorMotion v c d with hMdef
  have hMbase : M (X - x • w) = X + (L - x) • u := himg
  have hwparts : e.linearIsometryEquiv w = azimuthParts 0 (-Q) 0 σ := by
    rw [T.coords_w]
    ext i
    fin_cases i <;> simp [azimuthParts]
  have hbaseParts : e (X - x • w) = azimuthParts 0 (x * Q) 0 (-(x * σ)) := by
    rw [hback]
    ext i
    fin_cases i <;> simp [azimuthParts]
  have himageParts : e (M (X - x • w)) =
      azimuthParts 0 ((L - x) * Q) 0 ((L - x) * σ) := by
    rw [hMbase, happ, hX, zero_add, T.coords_u]
    ext i
    fin_cases i <;> simp [azimuthParts]
  have hmotion₀ : M.linearIsometryEquiv (e.linearIsometryEquiv.symm (azimuthParts 0 (-Q) 0 σ)) =
      e.linearIsometryEquiv.symm (azimuthParts 0 Q 0 σ) := by
    have h1 : e.linearIsometryEquiv.symm (azimuthParts 0 (-Q) 0 σ) = w := by
      rw [← hwparts, LinearIsometryEquiv.symm_apply_apply]
    have h2 : e.linearIsometryEquiv.symm (azimuthParts 0 Q 0 σ) = u := by
      have h3 : e.linearIsometryEquiv u = azimuthParts 0 Q 0 σ := by
        rw [T.coords_u]
        ext i
        fin_cases i <;> simp [azimuthParts]
      rw [← h3, LinearIsometryEquiv.symm_apply_apply]
    rw [h1, h2]
    exact T.motion_velocity
  obtain ⟨hc, o, hframe, ho⟩ := planarFrame_of_coords e M (X := x) (Y := L - x) hQ0 had
    (w := fun ρ α z => e.linearIsometryEquiv.symm (azimuthParts 0 ρ α z))
    (fun ρ α z => LinearIsometryEquiv.apply_symm_apply _ _) hbaseParts himageParts hmotion₀
    T.motion_normal (det_mirrorMotion hv c d)
  have ho0 : o 0 = w := by
    rw [ho]
    rw [← hwparts, LinearIsometryEquiv.symm_apply_apply]
  -- the closed direction and the later points of the ray
  have hGo : M.linearIsometryEquiv (o 0) = u := by
    rw [ho0]
    exact T.motion_velocity
  have hν₀ : edgeDir e s 0 v₀ = u := by
    have h1 : rayOut s 0 v₀ = e.linearIsometryEquiv u := by
      rw [T.coords_u]
      ext i
      fin_cases i <;> simp [rayOut, hv₀, hsa]
    rw [edgeDir, h1, LinearIsometryEquiv.symm_apply_apply]
  set P : ℝ → Point := fun t => X + t • u with hPdef
  have hPstep (t t' : ℝ) : P (t + t') - t' • edgeDir e s 0 v₀ = P t := by
    rw [hν₀, hPdef]
    module
  have hPparts (t : ℝ) : HasParts 0 (e (P t)) (t * Q) 0 (t * σ) := by
    have h1 : e (P t) = azimuthParts 0 (t * Q) 0 (t * σ) := by
      change e (X + t • u) = _
      rw [happ, hX, zero_add, T.coords_u]
      ext i
      fin_cases i <;> simp [azimuthParts]
    rw [h1]
    exact hasParts_azimuthParts _ _ _ _
  obtain ⟨ρ₀, hρ₀, hcrit⟩ := exists_two_critical hQ0 had haT hT₀1 hs hx
  have hphase (t : ℝ) : dirPhase (edgeDir e s 0) (twoShift e s 0 0) (P t) (X - x • w) =
      fun z : Dir => t * Q * s (z 0 ^ 2 + z 1 ^ 2) + x * Q * s (z 0 ^ 2 + z 2 ^ 2) +
        (t + x) * σ * z 0 := by
    funext z
    obtain ⟨p1, p2, p3⟩ := hPparts t
    obtain ⟨q1, q2, q3⟩ := hframe.base
    rw [dirPhase_two, inner_rayOut, inner_rayIn, p1, p2, p3, q1, q2, q3]
    ring
  have hsmooth := contDiff_two e hs.1 0 0
  obtain ⟨ρc, R, hρc, hR, hclear⟩ := exists_pathClear_at (P := P) (z₁ := X - x • w)
    (ν := edgeDir e s 0) (M := twoShift e s 0 0) hρ₀ hsmooth.1.continuous v₀ hPstep
    (fun t ht z hz hc0 => by
      rw [hphase t] at hc0
      rw [hv₀] at hz ⊢
      exact hcrit t ht z hz hc0) hx tail.unfolds
  -- the density
  have hn : Real.cos (row.key.nu * (0 - 0)) ≠ Real.cos (Real.pi * row.key.nu) := by
    have h3 := den_zero_ne row.key
    rw [Key.den, Real.arctan_zero, mul_zero] at h3
    rw [sub_zero, mul_zero]
    exact sub_ne_zero.mp h3
  have hn' : Real.cos (row.key.nu * (0 + 0)) ≠ Real.cos (Real.pi * row.key.nu) := by
    simpa using hn
  obtain ⟨ε₂, hε₂, hdensity⟩ := hc.exists_twoDensity (ν := row.key.nu) (ψ := 0) (φ := 0) hn hn'
  -- the front
  have hx0 : e (pts 0) 2 = x * σ := by
    rw [hstart, hfirst]
    simp
  have hy0 : e (X - x • w) 2 = -(x * σ) := by
    rw [hback]
    simp
  have hℓ : x + x = Real.sqrt ((x * Q + x * Q) ^ 2 +
      (e (pts 0) 2 - e (X - x • w) 2) ^ 2) := by
    rw [hx0, hy0]
    have h3 : (x * Q + x * Q) ^ 2 + (x * σ - -(x * σ)) ^ 2 = (x + x) ^ 2 := by
      linear_combination 4 * x ^ 2 * had
    rw [h3, Real.sqrt_sq (add_pos hx hx).le]
  have hplane (p : Point) (h0 : p 0 = x * Q) (h1 : p 1 = 0) :
      planePart p = ((x * Q : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, planePart, h0, h1]
    simp
  obtain ⟨ε₁, hε₁, hf⟩ := hasFront_oddWedge hβ2 hν (regular (.wedge β) hβπ _) (mul_pos hx hQ0)
    (mul_pos hx hQ0) (x₀ := e (pts 0)) (y₀ := e (X - x • w))
    (hplane _ (by rw [hstart, hfirst]; simp) (by rw [hstart, hfirst]; simp))
    (hplane _ (by rw [hback]; simp) (by rw [hback]; simp)) hℓ
  have hcentre : (![(e (pts 0) 2 - e (X - x • w) 2) / (x + x), 0, 0] : Dir) = v₀ := by
    rw [hx0, hy0, hv₀]
    have h3 : (x * σ - -(x * σ)) / (x + x) = σ := by
      rw [div_eq_iff (add_pos hx hx).ne']
      ring
    rw [h3]
  rw [hcentre] at hf
  -- the section
  obtain ⟨ρs, hρs, hsection⟩ := hframe.exists_sectionData hc haT hT₀1 hs
    (by rw [add_sub_cancel]; exact hL.ne')
  -- the cutoff of the directions
  have hnear : ∀ᶠ z : Dir in 𝓝 v₀, z 0 ^ 2 + z 1 ^ 2 < T₀ ∧ z 0 ^ 2 + z 2 ^ 2 < T₀ := by
    rw [hv₀]
    refine (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa)
      |>.and ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa))
  obtain ⟨ρn, hρn, hnball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨R₀, hR₀e⟩ : ∃ z, z = min ε₁ (min ε₂ (min (ρs / 2) (min (ρc / 2) ρn))) := ⟨_, rfl⟩
  have hR₀ : 0 < R₀ := by
    rw [hR₀e]
    exact lt_min hε₁ (lt_min hε₂ (lt_min (half_pos hρs) (lt_min (half_pos hρc) hρn)))
  have hR1 : R₀ ≤ ε₁ := hR₀e ▸ min_le_left _ _
  have hR2 : R₀ ≤ ε₂ := hR₀e ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R₀ ≤ ρs := hR₀e ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hρs.le)))
  have hR4 : R₀ ≤ ρc := hR₀e ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hρc.le))))
  have hR5 : R₀ ≤ ρn := hR₀e ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨bc, hbc, hbcs, hbc1, heven₁, heven₂⟩ := exists_even_cutoff σ hR₀
  rw [← hv₀] at hbcs hbc1
  obtain ⟨hq, hqs⟩ := hdensity bc hbc (by
    rw [← hv₀]
    exact hbcs.trans (Metric.ball_subset_ball hR2))
  have hqsub : tsupport (twoDensity row.key.nu 0 0 bc) ⊆ Metric.ball v₀ R₀ := hqs.trans hbcs
  have hqK (R' : ℝ) (hR' : R₀ ≤ R') :
      tsupport (twoDensity row.key.nu 0 0 bc) ⊆ Metric.closedBall v₀ R' :=
    hqsub.trans ((Metric.ball_subset_ball hR').trans Metric.ball_subset_closedBall)
  obtain ⟨χ, J, Ψ, ζ, ε, hsd, hclosed⟩ := hsection _ hq (by rw [← hv₀]; exact hqK ρs hR3)
  obtain ⟨ρ₁, hρ₁, t₁, ht₁, hone⟩ := exists_window (x + x) hR₀
  obtain ⟨δ₁, hδ₁, hfront⟩ := hf ρ₁ (hρ₁.mono hR1) bc hbc
    (hbcs.trans (Metric.ball_subset_ball hR1)) hbc1 heven₁ heven₂
  have hFront : HasFront (placedOddModes β e) (fun t => (ρ₁ t : ℂ))
      (edgeKernel (edgeDir e s 0) (twoShift e s 0 0) (twoDensity row.key.nu 0 0 bc))
      (pts 0) (X - x • w) δ₁ := by
    have h4 := hasFront_placedOdd hfront e
    have h5 : (fun (l : ℝ) (z : Point × Point) =>
        frontKernel (Real.pi / β) 0 0 bc l (e z.1) (e z.2)) =
        edgeKernel (edgeDir e s 0) (twoShift e s 0 0) (twoDensity row.key.nu 0 0 bc) := by
      funext l z
      rw [hnu]
      refine frontKernel_two e hs row.key.nu 0 0 (fun z' hz' => ?_) l z
      have h6 := hbcs (subset_tsupport bc hz')
      exact hnball ((Metric.mem_ball.mp h6).trans_le hR5)
    rwa [h5, AffineIsometryEquiv.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply] at h4
  -- the integral over the closed directions
  obtain ⟨δ₀, hδ₀, hlimit⟩ := exists_planar_section_limit hp hL hσ2 (b := bc) (hv₀ ▸ hbc1)
    (χs := χ) (J := J) (Ψ := Ψ) (c := fun z => ⟪pullDir M (edgeDir e s 0) (χ (0, z)), o 0⟫) hsd.radius (fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hclosed z hz
      rw [add_sub_cancel] at h2
      rw [← hQ]
      exact ⟨h1, h2, h3, by rw [h1]; exact h4⟩)
  -- the chain
  let D : SectionLink n :=
    { first := placedOddModes β e
      firstDelay := x + x
      model := Wd
      place := ed
      image := gd
      delay := dl
      center := pts
      base := X - x • w
      frame := o
      dir := edgeDir e s 0
      shift := twoShift e s 0 0
      density := twoDensity row.key.nu 0 0 bc
      turn := M
      chart := χ
      jacobian := J
      length := Ψ
      slope := ζ
      radius := ε }
  have htotal : x + x + ∑ j, dl j = L := by linarith [tail.total]
  have hfit : D.Fits L fun χ k => rowCircle χ L row k :=
    { regular := placedOddModes_regular hβπ regular e
      front := ⟨ρ₁, contDiff_infty.mpr hρ₁.smooth, hρ₁.compact, ⟨t₁, ht₁, hone⟩, δ₁, hδ₁, hFront⟩
      clear := ⟨R, hR, by
        have h3 := hclear.mono (K' := tsupport (twoDensity row.key.nu 0 0 bc)) (hqK ρc hR4) le_rfl
        have e1 : pullDir (AffineIsometryEquiv.refl ℝ Point) (edgeDir e s 0) = edgeDir e s 0 := by
          funext z
          rfl
        have e2 : pullShift (AffineIsometryEquiv.refl ℝ Point) (edgeDir e s 0)
            (twoShift e s 0 0) = twoShift e s 0 0 := by
          funext p
          simp [pullShift]
        rwa [e1, e2] at h3⟩
      dir_smooth := hsmooth.1
      shift_smooth := hsmooth.2
      unit := fun w₀ hw₀ => by
        have h3 := hnball ((Metric.mem_ball.mp (hqsub hw₀)).trans_le hR5)
        have h4 : ∀ᶠ z : Dir in 𝓝 w₀, z 0 ^ 2 + z 1 ^ 2 < T₀ :=
          (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const h3.1
        filter_upwards [h4] with z hz
        change ‖e.linearIsometryEquiv.symm (rayOut s 0 z)‖ = 1
        rw [LinearIsometryEquiv.norm_map]
        exact norm_rayOut_below hs hT₀1 0 hz
      returns := tail.last
      turn_eq := fun z => by
        rw [← tail.turn z, motionFrom_last]
        rfl
      first_pos := add_pos hx hx
      delay_pos := tail.pos
      total := htotal
      chart_data := hsd
      limit := ⟨δ₀, hδ₀, fun β' hβ' hβs hβ1 ρ hρ hρ1 γ hγ χc hχc => by
        have h4 := hlimit β' hβ' hβs hβ1 ρ hρ hρ1 γ hγ χc hχc
        refine (congrArg RapidDecay (funext fun k => ?_)).mpr h4
        rw [SectionLink.sectionIntegral]
        change pathSign Wd gd * _ - _ = _
        rw [tail.sign, one_mul]
        rfl⟩ }
  -- the marks lie in the face
  have hmarks : ∀ j, S (D.markCenter j) = D.markCenter j := by
    refine Fin.cases (hfix _ hbasea) (Fin.lastCases ?_ fun j => ?_)
    · change S (pts (Fin.last (n + 1))) = pts (Fin.last (n + 1))
      rw [tail.last]
      exact hfix _ hbasea
    · change S (pts j.castSucc) = pts j.castSucc
      have h1 : ∑ i ∈ Finset.Ici j, dl i ≤ ∑ i, dl i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => (tail.pos i).le
      have h2 : 0 ≤ ∑ i ∈ Finset.Ici j, dl i := Finset.sum_nonneg fun i _ => (tail.pos i).le
      rw [tail.places j]
      exact hfix _ (hflat _ (by linarith) (by linarith)).1
  have face : FaceSymmetry D S H :=
    { involutive := fun z => by
        refine e.injective ?_
        rw [hSe, hSe, negCoord_negCoord]
      measurable := by
        have h1 : H = {z | 0 < e z 1} := Set.ext hH
        have h2 : Continuous fun z => e z 1 :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp e.continuous
        rw [h1]
        exact (isOpen_lt continuous_const h2).measurableSet
      side := ae_faceReflection_side e hH
      marks := hmarks
      direction := by
        change S.linearIsometryEquiv (o 0) = o 0
        rw [ho0]
        exact hdirS
      odd := fun m z => by
        change (placedOddModes β e).mode m (S z) = -(placedOddModes β e).mode m z
        rw [placedOddModes_mode, placedOddModes_mode, hSdef, apply_faceReflection,
          oddWedgeModes_odd] }
  -- the local models and the doubled family
  set F := doubledFamily D.first (fun j => (Wd j).modes (ed j)) e with hFdef
  let W : Fin (n + 3) → WaveModel := Fin.cons (.wedge β) (Fin.snoc Wt (.image 0))
  let E : Fin (n + 3) → Point ≃ᵃⁱ[ℝ] Point := Fin.cons e (Fin.snoc et e)
  have hFD : ∀ z k, chainTrace F z k = chainTrace D.modes z k := fun z k =>
    chainTrace_doubledFamily D.first (fun j => (Wd j).modes (ed j)) e z k
  have dbl : ∀ j : Fin (n + 2), Doubles (F j.succ) ((W j.succ).modes (E j.succ)) S H := by
    refine Fin.lastCases ?_ fun j => ?_
    · have h1 : F (Fin.last (n + 1)).succ = WaveModel.free.modes e := by
        simp [hFdef, doubledFamily]
      have h2 : W (Fin.last (n + 1)).succ = .image 0 := by simp [W]
      have h3 : E (Fin.last (n + 1)).succ = e := by simp [E]
      rw [h1, h2, h3]
      exact doubles_free e hSe hH
    · have h1 : F j.castSucc.succ = (Wd j).modes (ed j) := by simp [hFdef, doubledFamily]
      have h2 : W j.castSucc.succ = Wt j := by simp [W]
      have h3 : E j.castSucc.succ = et j := by simp [E]
      rw [h1, h2, h3, hSm]
      exact tail.doubles j
  have hreg : ∀ j, (F j).Regular := by
    refine Fin.cases hfit.regular (Fin.lastCases ?_ fun j => ?_)
    · have h1 : F (Fin.last (n + 1)).succ = WaveModel.free.modes e := by
        simp [hFdef, doubledFamily]
      rw [h1]
      exact regular .free trivial _
    · have h1 : F j.castSucc.succ = (Wd j).modes (ed j) := by simp [hFdef, doubledFamily]
      rw [h1]
      have h2 := tail.unfolds
      have h3 : ∀ {m : ℕ} {W : Fin m → WaveModel} {e : Fin m → Point ≃ᵃⁱ[ℝ] Point}
          {g : (j : Fin m) → (W j).images.Element} {a : Fin m → ℝ} {x : Fin (m + 1) → Point}
          {P : ℝ → Point} {G : Point ≃ᵃⁱ[ℝ] Point} {t : ℝ},
          UnfoldsTo P m W e g a x G t → ∀ j, (W j).ByImages := by
        intro m
        induction m with
        | zero => exact fun _ j => j.elim0
        | succ m ih =>
          intro W e g a x P G t h
          exact Fin.cases h.2.1 (ih h.2.2.2.2.2.2)
      have h4 := h3 h2 j
      cases hj : Wd j with
      | free => exact regular .free trivial _
      | image m => exact regular (.image m) trivial _
      | wedge γ => rw [hj] at h4; exact h4.elim
      | edgeProduct γ => rw [hj] at h4; exact h4.elim
  have hW : ∀ j, (W j).Valid := by
    refine Fin.cases hβπ (Fin.lastCases ?_ fun j => ?_)
    · have h2 : W (Fin.last (n + 1)).succ = .image 0 := by simp [W]
      rw [h2]
      trivial
    · have h2 : W j.castSucc.succ = Wt j := by simp [W]
      rw [h2]
      have h4 := tail.byImages j
      cases hj : Wt j with
      | free => trivial
      | image m => trivial
      | wedge γ => rw [hj] at h4; exact h4.elim
      | edgeProduct γ => rw [hj] at h4; exact h4.elim
  have half : HalfModels F S H W E :=
    { symmetry := Fin.cases (fun h => (h rfl).elim) fun j _ => (dbl j).flip
      measure := Fin.cases rfl fun j => (dbl j).measure
      frequency := Fin.cases rfl fun j => (dbl j).frequency
      first := fun m z => wedge_mode_eq_indicator hβπ e hH m z
      later := Fin.cases (fun h => (h rfl).elim) fun j _ => (dbl j).mode }
  have hm : HasLinkModels v D.markCenter (linkDelay D.firstDelay D.delay) W E := by
    refine ⟨μ, hμ, Fin.cases ?_ (Fin.lastCases ?_ fun j => ?_)⟩
    · have h1 : x + x = 2 * x := by ring
      change _ ∩ Metric.ball (X - x • w) (x + x + μ) = _ ∩ Metric.ball (X - x • w) (x + x + μ)
      rw [h1]
      exact agree₁
    · have h1 : D.markCenter (Fin.last (n + 1)).succ = X - x • w := by
        change (Fin.cons (X - x • w) pts : Fin (n + 3) → Point) (Fin.last (n + 1)).succ = _
        rw [Fin.cons_succ, tail.last]
      have h2 : linkDelay D.firstDelay D.delay (Fin.last (n + 1)).succ = 0 := by
        simp [linkDelay]
      have h3 : W (Fin.last (n + 1)).succ = .image 0 := by simp [W]
      have h4 : E (Fin.last (n + 1)).succ = e := by simp [E]
      rw [h1, h2, h3, h4, zero_add]
      exact agree₂
    · have h1 : D.markCenter j.castSucc.succ = pts j.castSucc := by
        change (Fin.cons (X - x • w) pts : Fin (n + 3) → Point) j.castSucc.succ = _
        rw [Fin.cons_succ]
      have h2 : linkDelay D.firstDelay D.delay j.castSucc.succ = dl j := by
        simp [linkDelay, D]
      have h3 : W j.castSucc.succ = Wt j := by simp [W]
      have h4 : E j.castSucc.succ = et j := by simp [E]
      rw [h1, h2, h3, h4]
      exact tail.agree j
  have read := SectionLink.Fits.orbitRead_face hp hfit hv LocalModel.localComparison regular face
    (F := F) rfl hreg hFD hW hm half (O := O) hbase (by rw [hdir]; exact ho0.symm)
    tail.places B
  refine ⟨n, dl, tail.pos, by linarith, fun t ht => ?_, read⟩
  have htimes : t ∈ τ := by
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [t1, t2, t3, t4, t5]
  exact tail.times t htimes

end HearingTetrahedra.Wave.RowEvaluation
