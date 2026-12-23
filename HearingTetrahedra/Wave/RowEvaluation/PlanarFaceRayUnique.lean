import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorNeighbour
import HearingTetrahedra.Wave.RowEvaluation.FeetRadius
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceRayChain

/-!
# A planar ray is determined by six of its places

A ray that runs along a face stays on its line as long as the line meets no other face. Two
places on every side of the triangle of a planar row therefore determine the whole ray.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {a b c d : Face} {X Y Z : Point} {L : ℝ}
  {e : Point ≃ᵃⁱ[ℝ] Point} {Q σ : ℝ} {u u₁ w : Point} {l₁ l₂ l₃ : ℝ}

/-- A ray that agrees with a line along a face for some time, followed by points of the line that
meet no other face, stays on the line. -/
theorem ray_continues (hv : AffineIndependent ℝ v) {y : Path} (hy : y ∈ rays v L) {m : Face}
    {A q : Point} {t₀ α β T : ℝ} (hq : ‖q‖ = 1) (hqm : ⟪grad v m, q⟫ = 0) (hαβ : α < β)
    (hβT : β ≤ T) (known : ∀ r ∈ Icc α β, y r = A + (r - t₀) • q)
    (inU : ∀ r ∈ Ico β T, A + (r - t₀) • q ∈ offFaces v {m}) : y T = A + (T - t₀) • q := by
  set line : ℝ → Point := fun r => A + (r - t₀) • q with hline
  have cline : Continuous line := by fun_prop
  have hg : ‖grad v m‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m))
  have lip := lipschitz_of_periodicRay hy
  have main : ∀ T' ∈ Ico β T, ∀ r ∈ Icc α T', y r = line r := by
    intro T' hT'
    obtain ⟨ν, hν, ball⟩ := exists_ball_subset (isOpen_offFaces (v := v) {m}) cline
      (a := β) (b := T') (fun r hr => inU r ⟨hr.1, hr.2.trans_lt hT'.2⟩)
    set B : Set ℝ := {r | r ∈ Icc α T' ∧ y r ≠ line r} with hB
    by_contra hcon
    push Not at hcon
    have hne : B.Nonempty := by
      obtain ⟨r, hr, h⟩ := hcon
      exact ⟨r, hr, h⟩
    have hbdd : BddBelow B := ⟨α, fun r hr => hr.1.1⟩
    set τ := sInf B with hτ
    have hβτ : β ≤ τ := le_csInf hne fun r hr => by
      by_contra h
      exact hr.2 (known r ⟨hr.1.1, (not_le.mp h).le⟩)
    have hτT : τ ≤ T' := by
      obtain ⟨r, hr⟩ := hne
      exact (csInf_le hbdd hr).trans hr.1.2
    have before : ∀ r ∈ Ico α τ, y r = line r := by
      intro r hr
      by_contra h
      exact (csInf_le hbdd ⟨⟨hr.1, hr.2.le.trans hτT⟩, h⟩).not_gt hr.2
    have hατ : α < τ := hαβ.trans_le hβτ
    have closed : Icc α τ ⊆ {r | y r = line r} := by
      rw [← closure_Ico hατ.ne]
      exact closure_minimal before (isClosed_eq y.continuous cline)
    set D := min (τ - α) (ν / 2) with hD
    have hD0 : 0 < D := lt_min (sub_pos.mpr hατ) (half_pos hν)
    have after : ∀ r ∈ Icc α T', τ < r → r < τ + D → y r = line r := by
      intro r hr h1 h2
      set s := r - τ with hs
      have s0 : 0 < s := sub_pos.mpr h1
      have sD : s < D := by linarith
      have s1 : s ≤ τ - α := sD.le.trans (min_le_left _ _)
      have s2 : s ≤ ν / 2 := sD.le.trans (min_le_right _ _)
      have eτ : y τ = line τ := closed ⟨hατ.le, le_rfl⟩
      have em : y (τ - s) = line (τ - s) := closed ⟨by linarith, by linarith⟩
      obtain ⟨Γ, hΓ, -, hsp⟩ := periodicRay_shiftPath hy τ
      have sp (t : ℝ) : space (Γ t) = y (t + τ) := hsp t
      have inside : ∀ t ∈ Icc (-s) s, space (Γ t) ∈ offFaces v {m} := by
        intro t ht
        rw [sp]
        refine ball τ ⟨hβτ, hτT⟩ ?_
        rw [Metric.mem_ball, ← eτ]
        refine (lip.dist_le_mul _ _).trans_lt ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_right]
        exact (abs_le.mpr ⟨ht.1, ht.2⟩).trans_lt (s2.trans_lt (half_lt_self hν))
      set δ := y r - line r with hδ
      set g := grad v m with hg'
      set z := δ - (⟪g, δ⟫ / ‖g‖ ^ 2) • g with hz
      have gz : ⟪g, z⟫ = 0 := by
        rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hg, sub_self]
      have um := uniform_motion hΓ (I := {m}) (w := z) (fun k hk => by
        rw [Set.mem_singleton_iff.mp hk]
        exact gz) s0 inside
      rw [sp, sp, sp, zero_add, show s + τ = r by rw [hs]; ring,
        show -s + τ = τ - s by ring, em, eτ] at um
      have second : y r + line (τ - s) - (2 : ℝ) • line τ = δ := by
        have h3 : line (τ - s) + line r = (2 : ℝ) • line τ := by
          simp only [hline, hs]
          module
        rw [← h3, hδ]
        abel
      rw [second] at um
      have zz : z = 0 := by
        have h3 : ⟪z, z⟫ = 0 := by
          nth_rewrite 1 [hz]
          rw [inner_sub_left, um, real_inner_smul_left, gz, mul_zero, sub_zero]
        exact inner_self_eq_zero.mp h3
      have along : δ = (⟪g, δ⟫ / ‖g‖ ^ 2) • g := sub_eq_zero.mp (hz ▸ zz)
      have move : y r - y τ = δ + s • q := by
        rw [eτ, hδ]
        simp only [hline, hs]
        module
      have gq : ⟪δ, s • q⟫ = 0 := by
        rw [along, real_inner_smul_left, real_inner_smul_right, hqm, mul_zero, mul_zero]
      have short : ‖y r - y τ‖ ≤ s := by
        rw [← dist_eq_norm]
        refine (lip.dist_le_mul _ _).trans ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← hs, abs_of_pos s0]
      have sq : ‖δ‖ ^ 2 + s ^ 2 ≤ s ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) short 2
        rwa [move, norm_add_sq_real, gq, mul_zero, add_zero, norm_smul, hq, mul_one,
          Real.norm_of_nonneg s0.le] at h3
      have δ0 : δ = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      exact sub_eq_zero.mp δ0
    have lower : τ + D ≤ τ := by
      refine le_csInf hne fun r hr => ?_
      by_contra h
      rcases (csInf_le hbdd hr).eq_or_lt with h' | h'
      · apply hr.2
        rw [← h']
        exact closed ⟨hατ.le, le_rfl⟩
      · exact hr.2 (after r hr.1 h' (not_le.mp h))
    linarith
  rcases hβT.eq_or_lt with h | h
  · rw [← h]
    exact known β ⟨hαβ.le, le_rfl⟩
  · have closed : Icc β T ⊆ {r | y r = line r} := by
      rw [← closure_Ico h.ne]
      exact closure_minimal (fun r hr => main r hr r ⟨hαβ.le.trans hr.1, le_rfl⟩)
        (isClosed_eq y.continuous cline)
    exact closed ⟨h.le, le_rfl⟩

/-- A ray that moves between two points as fast as its speed allows is straight in between. -/
theorem ray_side {y : Path} (hy : y ∈ rays v L) {s t : ℝ} {A q : Point} (hst : s < t)
    (hq : ‖q‖ = 1) (hs : y s = A) (ht : y t = A + (t - s) • q) :
    ∀ r ∈ Icc s t, y r = A + (r - s) • q := by
  intro r hr
  have h0 : 0 < t - s := sub_pos.mpr hst
  have h1 : dist (y s) (y t) = t - s := by
    rw [hs, ht, dist_self_add_right, norm_smul, hq, mul_one, Real.norm_of_nonneg h0.le]
  rw [OrbitCover.side (lipschitz_of_periodicRay hy) hst h1 hr, hs, ht, add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ h0.ne']

namespace PlanarTriangle

variable (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃)

include T

/-- The same triangle traversed in the opposite direction. -/
theorem reverse : PlanarTriangle v a b d c X Z Y L e Q (-σ) (-w) (-u₁) (-u) l₃ l₂ l₁ := by
  have invol (m : Face) (q : Point) : faceTurn v m (faceTurn v m q) = q :=
    Submodule.reflection_reflection _ q
  have f := T.four
  have back (A B q : Point) (l : ℝ) (h : B = A + l • q) : A = B + l • (-q) := by
    rw [h, smul_neg, add_neg_cancel_right]
  exact
    { independent := T.independent
      four := ⟨f.ab, f.ad, f.ac, f.bd, f.bc, f.cd.symm⟩
      placement := T.placement
      pos₁ := T.pos₃
      pos₂ := T.pos₂
      pos₃ := T.pos₁
      length := by
        rw [← T.length]
        ring
      side₁ := back _ _ _ _ T.side₃
      side₂ := back _ _ _ _ T.side₂
      side₃ := back _ _ _ _ T.side₁
      norm_u := by rw [norm_neg, T.norm_w]
      norm_u₁ := by rw [norm_neg, T.norm_u₁]
      norm_w := by rw [norm_neg, T.norm_u]
      reflect_c := by rw [map_neg, T.reflect_d, invol]
      reflect_d := by rw [map_neg, T.reflect_c, invol]
      Q_pos := T.Q_pos
      unit := by
        rw [neg_sq]
        exact T.unit
      Q_eq := by
        rw [add_comm (grad v d)]
        exact T.Q_eq
      coords_u := by
        rw [map_neg, T.coords_w]
        ext i
        fin_cases i <;> simp
      coords_w := by
        rw [map_neg, T.coords_u]
        ext i
        fin_cases i <;> simp
      X_bary := ⟨T.X_bary.1, T.X_bary.2.1, T.X_bary.2.2.2, T.X_bary.2.2.1⟩
      Y_bary := ⟨T.Z_bary.1, T.Z_bary.2.1, T.Z_bary.2.2.2, T.Z_bary.2.2.1⟩
      Z_bary := ⟨T.Y_bary.1, T.Y_bary.2.1, T.Y_bary.2.2.2, T.Y_bary.2.2.1⟩
      right_c := T.right_d
      right_d := T.right_c }

/-- The points inside the three sides meet no face besides the face of the ray, and the
velocities of the sides are parallel to this face. -/
theorem sides_inside :
    (⟪grad v a, u⟫ = 0 ∧ ∀ s ∈ Ioo 0 l₁, X + s • u ∈ offFaces v {a}) ∧
      (⟪grad v a, u₁⟫ = 0 ∧ ∀ s ∈ Ioo 0 l₂, Y + s • u₁ ∈ offFaces v {a}) ∧
        (⟪grad v a, w⟫ = 0 ∧ ∀ s ∈ Ioo 0 l₃, Z + s • w ∈ offFaces v {a}) := by
  obtain ⟨Xa, Xb, Xc, Xd⟩ := T.X_bary
  obtain ⟨Ya, Yb, Yc, Yd⟩ := T.Y_bary
  obtain ⟨Za, Zb, Zc, Zd⟩ := T.Z_bary
  have f := T.four
  have cover : ∀ m : Face, m = a ∨ m = b ∨ m = c ∨ m = d := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := f
    have all : ∀ p q r s m : Fin 4, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
        m = p ∨ m = q ∨ m = r ∨ m = s := by decide
    exact fun m => all a b c d m hab hac had hbc hbd hcd
  have flat (A B q : Point) (l : ℝ) (h : B = A + l • q) (hl : 0 < l)
      (hA : FourFacePaths.bary v a A = 0) (hB : FourFacePaths.bary v a B = 0) : ⟪grad v a, q⟫ = 0 := by
    have h1 := bary_sub v a B A
    rw [hA, hB, sub_zero, h, add_sub_cancel_left, real_inner_smul_right, eq_comm,
      mul_eq_zero] at h1
    exact h1.resolve_left hl.ne'
  have inside (A B q : Point) (l : ℝ) (hB : B = A + l • q)
      (h : ∀ m, m ≠ a → 0 ≤ FourFacePaths.bary v m A ∧ 0 ≤ FourFacePaths.bary v m B ∧
        (0 < FourFacePaths.bary v m A ∨ 0 < FourFacePaths.bary v m B)) :
      ∀ s ∈ Ioo 0 l, A + s • q ∈ offFaces v {a} := fun s hs m hm =>
    bary_pos_inside m hB (h m hm).1 (h m hm).2.1 (h m hm).2.2 hs.1 hs.2
  refine ⟨⟨flat X Y u l₁ T.side₁ T.pos₁ Xa Ya, inside X Y u l₁ T.side₁ ?_⟩,
    ⟨flat Y Z u₁ l₂ T.side₂ T.pos₂ Ya Za, inside Y Z u₁ l₂ T.side₂ ?_⟩,
    ⟨flat Z X w l₃ T.side₃ T.pos₃ Za Xa, inside Z X w l₃ T.side₃ ?_⟩⟩
  · intro m hm
    rcases cover m with h | h | h | h <;> rw [h] at hm ⊢
    · exact (hm rfl).elim
    · exact ⟨Xb.ge, Yb.le, Or.inr Yb⟩
    · exact ⟨Xc.le, Yc.ge, Or.inl Xc⟩
    · exact ⟨Xd.le, Yd.le, Or.inl Xd⟩
  · intro m hm
    rcases cover m with h | h | h | h <;> rw [h] at hm ⊢
    · exact (hm rfl).elim
    · exact ⟨Yb.le, Zb.le, Or.inl Yb⟩
    · exact ⟨Yc.ge, Zc.le, Or.inr Zc⟩
    · exact ⟨Yd.le, Zd.ge, Or.inl Yd⟩
  · intro m hm
    rcases cover m with h | h | h | h <;> rw [h] at hm ⊢
    · exact (hm rfl).elim
    · exact ⟨Zb.le, Xb.ge, Or.inl Zb⟩
    · exact ⟨Zc.le, Xc.le, Or.inl Zc⟩
    · exact ⟨Zd.ge, Xd.le, Or.inr Xd⟩

/-- **Six places determine a planar ray.** A ray that agrees with the ray of the triangle at the
base point and at two times on every side is that ray. -/
theorem ray_unique {x : ℝ} (hx : 0 < x) (h₁ : 4 * x < l₁) (h₂ : 4 * x < l₂) (h₃ : 4 * x < l₃)
    {p y : Path} (hp : p ∈ rays v L) (hy : y ∈ rays v L)
    (s₁ : ∀ t ∈ Icc 0 l₁, p (x + t) = X + t • u)
    (s₂ : ∀ t ∈ Icc 0 l₂, p (x + l₁ + t) = Y + t • u₁)
    (s₃ : ∀ t ∈ Icc 0 l₃, p (x + l₁ + l₂ + t) = Z + t • w)
    (y0 : y 0 = p 0) (y1 : y (2 * x) = p (2 * x)) (y2 : y l₁ = p l₁)
    (y3 : y (l₁ + 2 * x) = p (l₁ + 2 * x)) (y4 : y (l₁ + l₂) = p (l₁ + l₂))
    (y5 : y (l₁ + l₂ + 2 * x) = p (l₁ + l₂ + 2 * x)) : y = p := by
  have hv := T.independent
  have hL := T.length
  have perp := PeriodicRay.periodic hp
  have pery := PeriodicRay.periodic hy
  obtain ⟨⟨a₁, i₁⟩, ⟨a₂, i₂⟩, ⟨a₃, i₃⟩⟩ := T.sides_inside
  -- two places on a side give the next corner
  have corner (A q : Point) (t₀ l s t : ℝ) (hq : ‖q‖ = 1) (hqa : ⟪grad v a, q⟫ = 0)
      (hi : ∀ r ∈ Ioo 0 l, A + r • q ∈ offFaces v {a}) (hs : t₀ < s) (hst : s < t)
      (htl : t ≤ t₀ + l) (ys : y s = A + (s - t₀) • q) (yt : y t = A + (t - t₀) • q) :
      y (t₀ + l) = A + l • q := by
    have known := ray_side hy hst hq ys (A := A + (s - t₀) • q) (by
      rw [yt, add_assoc, ← add_smul]
      congr 2
      ring)
    have h := ray_continues hv hy (m := a) (A := A) (q := q) (t₀ := t₀) (α := s) (β := t)
      (T := t₀ + l) hq hqa hst htl (fun r hr => by
        rw [known r hr, add_assoc, ← add_smul]
        congr 2
        ring) (fun r hr => hi _ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    rwa [add_sub_cancel_left] at h
  have at₁ (s t : ℝ) (hs : s = x + t) (ht : t ∈ Icc 0 l₁) : p s = X + (s - x) • u := by
    rw [hs, s₁ t ht, add_sub_cancel_left]
  have at₂ (s t : ℝ) (hs : s = x + l₁ + t) (ht : t ∈ Icc 0 l₂) :
      p s = Y + (s - (x + l₁)) • u₁ := by
    rw [hs, s₂ t ht, add_sub_cancel_left]
  have at₃ (s t : ℝ) (hs : s = x + l₁ + l₂ + t) (ht : t ∈ Icc 0 l₃) :
      p s = Z + (s - (x + l₁ + l₂)) • w := by
    rw [hs, s₃ t ht, add_sub_cancel_left]
  have cY : y (x + l₁) = Y := by
    rw [corner X u x l₁ (2 * x) l₁ T.norm_u a₁ i₁ (by linarith) (by linarith) (by linarith)
      (y1.trans (at₁ _ x (by ring) ⟨hx.le, by linarith⟩))
      (y2.trans (at₁ _ (l₁ - x) (by ring) ⟨by linarith, by linarith⟩)), ← T.side₁]
  have cZ : y (x + l₁ + l₂) = Z := by
    rw [corner Y u₁ (x + l₁) l₂ (l₁ + 2 * x) (l₁ + l₂) T.norm_u₁ a₂ i₂ (by linarith)
      (by linarith) (by linarith)
      (y3.trans (at₂ _ x (by ring) ⟨hx.le, by linarith⟩))
      (y4.trans (at₂ _ (l₂ - x) (by ring) ⟨by linarith, by linarith⟩)), ← T.side₂]
  have cX : y (x + L) = X := by
    have h0 : y L = p L := by
      rw [show L = 0 + L from (zero_add L).symm, pery, perp, y0]
    have h := corner Z w (x + l₁ + l₂) l₃ (l₁ + l₂ + 2 * x) L T.norm_w a₃ i₃ (by linarith)
      (by linarith) (by linarith)
      (y5.trans (at₃ _ x (by ring) ⟨hx.le, by linarith⟩))
      (h0.trans (at₃ _ (l₃ - x) (by linarith) ⟨by linarith, by linarith⟩))
    rw [← T.side₃] at h
    rw [show x + L = x + l₁ + l₂ + l₃ by rw [← hL]; ring]
    exact h
  have cX0 : y x = X := by rw [← pery x, cX]
  -- the three sides
  have q₁ := ray_side hy (s := x) (t := x + l₁) (A := X) (q := u) (by linarith [T.pos₁])
    T.norm_u cX0 (by rw [cY, add_sub_cancel_left, ← T.side₁])
  have q₂ := ray_side hy (s := x + l₁) (t := x + l₁ + l₂) (A := Y) (q := u₁)
    (by linarith [T.pos₂]) T.norm_u₁ cY (by rw [cZ, add_sub_cancel_left, ← T.side₂])
  have q₃ := ray_side hy (s := x + l₁ + l₂) (t := x + L) (A := Z) (q := w)
    (by linarith [T.pos₃]) T.norm_w cZ (by
      rw [cX, show x + L - (x + l₁ + l₂) = l₃ by rw [← hL]; ring, ← T.side₃])
  have all : ∀ s ∈ Ico 0 L, y (x + s) = p (x + s) := by
    intro s hs
    rcases le_total s l₁ with h | h
    · rw [q₁ _ ⟨by linarith [hs.1], by linarith⟩, s₁ s ⟨hs.1, h⟩, add_sub_cancel_left]
    rcases le_total s (l₁ + l₂) with h' | h'
    · rw [q₂ _ ⟨by linarith, by linarith⟩,
        at₂ (x + s) (s - l₁) (by ring) ⟨by linarith, by linarith⟩]
    · rw [q₃ _ ⟨by linarith, by linarith [hs.2]⟩,
        at₃ (x + s) (s - l₁ - l₂) (by ring) ⟨by linarith, by linarith [hs.2]⟩]
  ext1 r
  have pos : 0 < L := by linarith [T.pos₁, T.pos₂, T.pos₃]
  have per : Function.Periodic (fun s => y (x + s) - p (x + s)) L := by
    intro s
    simp only [← add_assoc]
    rw [pery, perp]
  obtain ⟨s, hs, h⟩ := per.exists_mem_Ico₀ pos (r - x)
  simp only [add_sub_cancel] at h
  rw [all s hs, sub_self, sub_eq_zero] at h
  exact h

end PlanarTriangle

end HearingTetrahedra.Wave.RowEvaluation
