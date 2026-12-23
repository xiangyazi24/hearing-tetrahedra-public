import HearingTetrahedra.Wave.PeriodicTrace.ComponentCoverPolygon
import HearingTetrahedra.Wave.PeriodicTrace.ComponentCoverConnected
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedSymmetry
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-!
# The finite component cover of one periodic ray space

Suppose every periodic ray of period `L` is a closed polygon with a bounded number of legs.  Its
corners have exact face sets which form a contact word, and its velocities obey the reflection
law.  Two rays with the same word have parallel legs, so all rays of one word are the unit speed
traversals, from all time origins, of a compact convex set of corner tuples. This gives a finite
cover of the ray space by compact connected sets, and hence finitely many compact carriers.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open scoped Topology RealInnerProductSpace ContDiff
open TetraGram hiding volume
open FourFacePaths CompressedRays FirstActive

variable {v : Fin 4 → Point} {n : ℕ} {L : ℝ}

/-- Every ray of period `L` is a closed polygon with at most `n + 1` legs: it is
affine between consecutive times of a list of `n + 2` marks spanning a period. -/
def PolygonalRays (v : Fin 4 → Point) (L : ℝ) (n : ℕ) : Prop :=
  ∀ y ∈ rays v L, ∃ τ : ℕ → ℝ, Monotone τ ∧ τ (n + 1) = τ 0 + L ∧
    ∀ k < n + 1, ∃ c d : Point, ∀ t ∈ Icc (τ k) (τ (k + 1)), y t = c + t • d

/-- A periodic ray which is affine on a time interval of positive length has unit
velocity there. -/
theorem norm_velocity_of_affine {y : Path} (hy : PeriodicRay v L y) {α β : ℝ} (hab : α < β)
    {c d : Point} (h : ∀ t ∈ Icc α β, y t = c + t • d) : ‖d‖ = 1 := by
  obtain ⟨Γ, hΓ, _, hs⟩ := hy
  obtain ⟨m, hm, hg⟩ : ∃ m ∈ Ioo α β, ¬ Hyperbolic (Γ m) := by
    by_contra hc
    push Not at hc
    have h1 := (OrbitCover.countable_hyperbolic hΓ).mono (show Ioo α β ⊆ _ from hc)
    exact absurd (Cardinal.Real.Ioo_countable_iff.mp h1) (not_le.mpr hab)
  set ξ := (OrbitCover.lift (Γ m)).val.2.1 with hξ
  have unit : ‖ξ‖ = 1 := by
    have h3 := (OrbitCover.lift (Γ m)).property.2.2
    rw [OrbitCover.lift_freq, (hΓ.1 m).2, ← hξ] at h3
    nlinarith [norm_nonneg ξ]
  have e : d = ξ := by
    refine ext_inner_right ℝ fun w => ?_
    have obs : OrbitCover.LocalObservable v univ fun z => ⟪z.1.1, w⟫ :=
      { smooth := fun _ _ _ _ =>
          ((contDiff_fst.comp contDiff_fst).inner ℝ contDiff_const).contDiffAt
        invariant := fun z z' _ _ _ _ h => by rw [h.1] }
    have h2 := obs.hasDerivAt_of_glancing isOpen_univ hΓ (mem_univ (space (Γ m)))
      ((OrbitCover.glancing_or_hyperbolic _).resolve_right hg)
    have hf : fderiv ℝ (fun z : Ambient => ⟪z.1.1, w⟫) (OrbitCover.lift (Γ m)).val
        (OrbitCover.flow (OrbitCover.lift (Γ m)).val) = ⟪ξ, w⟫ := by
      let ℓ : Ambient →L[ℝ] ℝ := ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ Point ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))
      have h1 : (fun z : Ambient => ⟪z.1.1, w⟫) = ℓ := by
        funext z
        exact real_inner_comm w z.1.1
      rw [h1, ℓ.fderiv]
      exact real_inner_comm ξ w
    have h3 : OrbitCover.along (fun z => ⟪z.1.1, w⟫) Γ = fun t => ⟪y t, w⟫ := by
      funext t
      rw [OrbitCover.along, OrbitCover.lift_space, hs]
    rw [hf, h3] at h2
    have h4 : HasDerivAt (fun t : ℝ => ⟪c + t • d, w⟫) ⟪d, w⟫ m := by
      have h5 : HasDerivAt (fun t : ℝ => c + t • d) d m := by
        simpa using ((hasDerivAt_id m).smul_const d).const_add c
      simpa using h5.inner ℝ (hasDerivAt_const m w)
    refine h4.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht
    rw [h t (Ioo_subset_Icc_self ht)]
  rw [e, unit]

/-- At a corner of a periodic ray the incoming and outgoing velocities have the
same component along every direction tangent to the faces through the corner. -/
theorem ray_reflection {y : Path} (hy : PeriodicRay v L y) {t a_time : ℝ} {a b : Point}
    (ha : 0 < a_time) (hl : ∀ s ∈ Icc (t - a_time) t, y s = y t + (s - t) • a) {b_time : ℝ}
    (hb : 0 < b_time) (hr : ∀ s ∈ Icc t (t + b_time), y s = y t + (s - t) • b) :
    ∀ w ∈ tangent v (y t), ⟪w, a⟫ = ⟪w, b⟫ := by
  intro w hw
  obtain ⟨Γ, hΓ, _, hs⟩ := periodicRay_shiftPath hy t
  have inside := PeriodicRay.inside hy t
  have off : y t ∈ OrbitCover.offFaces v (faces v (y t) : Set Face) := fun k hk =>
    lt_of_le_of_ne (inside k) fun h => hk (Finset.mem_coe.mpr (mem_faces.mpr h.symm))
  have near : ∀ᶠ u in 𝓝 (0 : ℝ), y (u + t) ∈ OrbitCover.offFaces v (faces v (y t) : Set Face) := by
    have hc : Continuous fun u : ℝ => y (u + t) := y.continuous.comp (continuous_add_const t)
    refine hc.continuousAt.preimage_mem_nhds ((OrbitCover.isOpen_offFaces _).mem_nhds ?_)
    simpa using off
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp near
  set δ := min (min a_time b_time) (r / 2) with hδ
  have δ0 : 0 < δ := lt_min (lt_min ha hb) (half_pos hr0)
  have δa : δ ≤ a_time := (min_le_left _ _).trans (min_le_left _ _)
  have δb : δ ≤ b_time := (min_le_left _ _).trans (min_le_right _ _)
  have δr : δ ≤ r / 2 := min_le_right _ _
  have h := OrbitCover.uniform_motion hΓ (I := (faces v (y t) : Set Face)) (w := w)
    (fun k hk => hw k (Finset.mem_coe.mp hk)) δ0 fun u hu => by
      rw [hs]
      refine hball ?_
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ⟨hu.1, hu.2⟩).trans_lt (by linarith)
  have e0 : space (Γ 0) = y t := by
    rw [hs]
    exact congrArg y (zero_add t)
  have e1 : space (Γ δ) = y t + δ • b := by
    rw [hs]
    change y (δ + t) = _
    rw [hr (δ + t) ⟨by linarith, by linarith⟩, add_sub_cancel_right]
  have e2 : space (Γ (-δ)) = y t + (-δ) • a := by
    rw [hs]
    change y (-δ + t) = _
    rw [hl (-δ + t) ⟨by linarith, by linarith⟩, add_sub_cancel_right]
  have e : y t + δ • b + (y t + (-δ) • a) - (2 : ℝ) • y t = δ • (b - a) := by module
  rw [e0, e1, e2, e, real_inner_smul_left, inner_sub_left] at h
  have h' := (mul_eq_zero.mp h).resolve_left δ0.ne'
  rw [real_inner_comm a, real_inner_comm b]
  linarith

/-- A polygonal periodic ray has a right velocity at every time. -/
theorem exists_right_velocity {y : Path} (hy : PeriodicRay v L y) (hL : 0 < L) {τ : ℕ → ℝ}
    (hτ : τ (n + 1) = τ 0 + L)
    (ha : ∀ k < n + 1, ∃ c d : Point, ∀ t ∈ Icc (τ k) (τ (k + 1)), y t = c + t • d) (t : ℝ) :
    ∃ b : Point, ∃ δ > 0, ∀ s ∈ Icc t (t + δ), y s = y t + (s - t) • b := by
  classical
  set t' := toIcoMod hL (τ 0) t with ht'
  have hm := toIcoMod_mem_Ico hL (τ 0) t
  rw [← ht'] at hm
  have ex : ∃ k, t' < τ (k + 1) := ⟨n, by rw [hτ]; exact hm.2⟩
  set k := Nat.find ex with hk
  have up : t' < τ (k + 1) := Nat.find_spec ex
  have kn : k < n + 1 := Nat.lt_succ_of_le (Nat.find_min' ex (by rw [hτ]; exact hm.2))
  have low : τ k ≤ t' := by
    rcases Nat.eq_zero_or_pos k with e | e
    · rw [e]
      exact hm.1
    · have h := Nat.find_min ex (show k - 1 < Nat.find ex by omega)
      rwa [Nat.sub_add_cancel e, not_lt] at h
  obtain ⟨c, d, h⟩ := ha k kn
  refine ⟨d, τ (k + 1) - t', sub_pos.mpr up, fun s hs => ?_⟩
  have per := (PeriodicRay.periodic hy).zsmul (toIcoDiv hL (τ 0) t)
  have e : t' = t - toIcoDiv hL (τ 0) t • L := rfl
  have move : ∀ u, y (u - toIcoDiv hL (τ 0) t • L) = y u := fun u => per.sub_eq u
  have hs' : s - toIcoDiv hL (τ 0) t • L ∈ Icc (τ k) (τ (k + 1)) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have es : s - toIcoDiv hL (τ 0) t • L = t' + (s - t) := by
    rw [e]
    ring
  rw [← move s, ← move t, ← e, h _ hs', h t' ⟨low, up.le⟩, es]
  module

/-- Two right velocities of a path at one time agree. -/
theorem right_velocity_unique {y : ℝ → Point} {t δ ε : ℝ} {a b : Point} (hδ : 0 < δ) (hε : 0 < ε)
    (ha : ∀ s ∈ Icc t (t + δ), y s = y t + (s - t) • a)
    (hb : ∀ s ∈ Icc t (t + ε), y s = y t + (s - t) • b) : a = b := by
  have m0 : 0 < min δ ε := lt_min hδ hε
  have h1 := ha (t + min δ ε) ⟨by linarith, by linarith [min_le_left δ ε]⟩
  have h2 := hb (t + min δ ε) ⟨by linarith, by linarith [min_le_right δ ε]⟩
  rw [h1, add_sub_cancel_left] at h2
  exact smul_right_injective Point m0.ne' (add_left_cancel h2)

/-- The corner data of a ray: unit leg directions obeying the reflection law at
the corners, with the ray equal to the polygon from a time origin. -/
theorem exists_corners {y : Path} (hy : y ∈ rays v L) (hL : 0 < L)
    (poly : PolygonalRays v L n) :
    ∃ X u : Fin (n + 1) → Point, (∀ i, ‖u i‖ = 1) ∧
      (∀ i, ∀ w : Point, (∀ f ∈ faces v (X i), ⟪grad v f, w⟫ = 0) →
        ⟪w, u (i - 1)⟫ = ⟪w, u i⟫) ∧
      X ∈ directedCorners v (fun i => faces v (X i)) u L ∧
      ∃ s ∈ Icc 0 L, ∀ t, y t = polygonLoop L u X (t + s) := by
  obtain ⟨τ, mono, hτ, ha⟩ := poly y hy
  have per := PeriodicRay.periodic hy
  choose b δ δ0 hb using fun t => exists_right_velocity hy hL hτ ha t
  have unit : ∀ t, ‖b t‖ = 1 := fun t => by
    refine norm_velocity_of_affine hy (show t < t + δ t by linarith [δ0 t])
      (c := y t - t • b t) fun s hs => ?_
    rw [hb t s hs]
    module
  have bper : ∀ t, b (t + L) = b t := fun t => by
    refine right_velocity_unique (y := y) (δ0 (t + L)) (δ0 t) (fun s hs => ?_) (hb t)
    have h := hb (t + L) (s + L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [per s, per t, add_sub_add_right_eq_sub] at h
  have leg : ∀ k < n + 1, y (τ (k + 1)) - y (τ k) = (τ (k + 1) - τ k) • b (τ k) ∧
      ∀ s ∈ Icc (τ k) (τ (k + 1)), y s = y (τ k) + (s - τ k) • b (τ k) := by
    intro k hk
    have le := mono (Nat.le_succ k)
    have along : ∀ s ∈ Icc (τ k) (τ (k + 1)), y s = y (τ k) + (s - τ k) • b (τ k) := by
      intro s hs
      rcases le.eq_or_lt with e | lt
      · have hs' : s = τ k := le_antisymm (hs.2.trans e.ge) hs.1
        rw [hs', sub_self, zero_smul, add_zero]
      obtain ⟨c, d, h⟩ := ha k hk
      have hd : ∀ s ∈ Icc (τ k) (τ (k + 1)), y s = y (τ k) + (s - τ k) • d := by
        intro s hs
        rw [h s hs, h (τ k) ⟨le_rfl, le⟩]
        module
      have e : d = b (τ k) := by
        refine right_velocity_unique (y := y) (sub_pos.mpr lt) (δ0 (τ k)) (fun s hs => hd s ?_)
          (hb (τ k))
        exact ⟨hs.1, by linarith [hs.2]⟩
      rw [hd s hs, e]
    refine ⟨?_, along⟩
    rw [along (τ (k + 1)) ⟨le, le_rfl⟩, add_sub_cancel_left]
  set X : Fin (n + 1) → Point := fun i => y (τ i.val) with hX
  set u : Fin (n + 1) → Point := fun i => b (τ i.val) with hu
  have vals : ∀ k < n + 1, (cornerIndex n k).val = k := fun k hk => by
    simp [cornerIndex, Nat.mod_eq_of_lt hk]
  have last : cornerIndex n (n + 1) = 0 := by
    apply Fin.ext
    simp [cornerIndex]
  have atX : ∀ k ≤ n + 1, X (cornerIndex n k) = y (τ k) ∧ u (cornerIndex n k) = b (τ k) := by
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · simp only [hX, hu, vals k hk, and_self]
    · simp only [hX, hu, last, Fin.val_zero, hτ, per (τ 0), bper, and_self]
  have len : ∀ k < n + 1, X (cornerIndex n k + 1) - X (cornerIndex n k) =
      (τ (k + 1) - τ k) • u (cornerIndex n k) ∧
      legLength u X (cornerIndex n k) = τ (k + 1) - τ k := by
    intro k hk
    have h : X (cornerIndex n k + 1) - X (cornerIndex n k) =
        (τ (k + 1) - τ k) • u (cornerIndex n k) := by
      rw [← cornerIndex_succ, (atX (k + 1) hk).1, (atX k hk.le).1, (atX k hk.le).2, (leg k hk).1]
    refine ⟨h, ?_⟩
    have h1 : ‖u (cornerIndex n k)‖ = 1 := unit _
    rw [legLength, h, real_inner_smul_right, real_inner_self_eq_norm_sq, h1, one_pow, mul_one]
  have sums : ∀ k ≤ n + 1, elapsed u X k = τ k - τ 0 := by
    intro k hk
    rw [elapsed, ← Finset.sum_range_sub τ k]
    exact Finset.sum_congr rfl fun j hj =>
      (len j ((Finset.mem_range.mp hj).trans_le hk)).2
  have total : ∑ i, legLength u X i = L := by
    have h : ∑ i, legLength u X i = elapsed u X (n + 1) := by
      rw [elapsed, ← Fin.sum_univ_eq_sum_range (fun j => legLength u X (cornerIndex n j))]
      exact Finset.sum_congr rfl fun i _ => by rw [cornerIndex_val]
    rw [h, sums _ le_rfl, hτ, add_sub_cancel_left]
  have legs : ∀ i, 0 ≤ legLength u X i ∧ X (i + 1) - X i = legLength u X i • u i := by
    intro i
    have h := len i.val i.isLt
    rw [cornerIndex_val] at h
    refine ⟨?_, ?_⟩
    · rw [h.2]
      exact sub_nonneg.mpr (mono (Nat.le_succ _))
    · rw [h.2]
      exact h.1
  have mem : X ∈ directedCorners v (fun i => faces v (X i)) u L :=
    ⟨fun i _ => ⟨PeriodicRay.inside hy _, fun f hf => mem_faces.mp hf⟩, legs, total⟩
  have law : ∀ i, ∀ w : Point, (∀ f ∈ faces v (X i), ⟪grad v f, w⟫ = 0) →
      ⟪w, u (i - 1)⟫ = ⟪w, u i⟫ := by
    intro i w hw
    obtain ⟨k, k0, kn, ki⟩ : ∃ k, 0 < k ∧ k ≤ n + 1 ∧ cornerIndex n k = i := by
      rcases Nat.eq_zero_or_pos i.val with e | e
      · refine ⟨n + 1, Nat.succ_pos n, le_rfl, ?_⟩
        rw [last]
        exact (Fin.ext e).symm
      · exact ⟨i.val, e, i.isLt.le, cornerIndex_val i⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have prev : i - 1 = cornerIndex n j := by
      rw [← ki, cornerIndex_succ, add_sub_cancel_right]
    rw [prev, (atX j (by omega)).2, ← ki, (atX _ kn).2]
    have le := mono (Nat.le_succ j)
    rcases le.eq_or_lt with e | lt
    · rw [Nat.succ_eq_add_one] at e
      rw [e]
    have along := (leg j (by omega)).2
    refine ray_reflection hy (t := τ (j + 1)) (sub_pos.mpr lt) (fun s hs => ?_) (δ0 _)
      (hb _) w fun f hf => hw f ?_
    · rw [sub_sub_cancel] at hs
      rw [along s hs, along (τ (j + 1)) ⟨le, le_rfl⟩]
      module
    · rwa [← ki, (atX _ kn).1]
  refine ⟨X, u, fun i => unit _, law, mem, toIcoMod hL 0 (-τ 0), ?_, fun t => ?_⟩
  · have h := toIcoMod_mem_Ico hL 0 (-τ 0)
    rw [zero_add] at h
    exact Ico_subset_Icc_self h
  have h0 : ∀ i, 0 ≤ legLength u X i := fun i => (legs i).1
  have hd : ∀ i, X (i + 1) - X i = legLength u X i • u i := fun i => (legs i).2
  have pper := periodic_polygonLoop hL.ne' u X
  have one : ∀ r ∈ Icc 0 L, y (τ 0 + r) = polygonLoop L u X r := by
    intro r hr
    have e0 : elapsed u X 0 = 0 := Finset.sum_range_zero _
    obtain ⟨k, hk, h1, h2⟩ := exists_between_marks (S := elapsed u X) (m := n) (t := r)
      (e0.le.trans hr.1) (hr.2.trans (elapsed_total total).ge)
    rw [polygonLoop_piece hL h0 hd total k h1 h2, (atX k hk.le).1, (atX k hk.le).2]
    rw [sums k hk.le] at h1 ⊢
    rw [sums (k + 1) hk] at h2
    rw [(leg k hk).2 (τ 0 + r) ⟨by linarith, by linarith⟩]
    congr 2
    ring
  set r := toIcoMod hL 0 (t - τ 0) with hr
  have rm := toIcoMod_mem_Ico hL 0 (t - τ 0)
  rw [zero_add, ← hr] at rm
  set m := toIcoDiv hL 0 (t - τ 0) with hm
  have er : r = t - τ 0 - m • L := rfl
  have e1 : y t = y (τ 0 + r) := by
    rw [← (per.zsmul m).sub_eq t, er]
    congr 1
    ring
  have e2 : polygonLoop L u X (t + toIcoMod hL 0 (-τ 0)) = polygonLoop L u X r := by
    have h : t + toIcoMod hL 0 (-τ 0) = r + (m - toIcoDiv hL 0 (-τ 0)) • L := by
      have h' : toIcoMod hL 0 (-τ 0) = -τ 0 - toIcoDiv hL 0 (-τ 0) • L := rfl
      rw [h', er, sub_smul]
      ring
    rw [h]
    exact pper.zsmul _ r
  rw [e1, e2, one r (Ico_subset_Icc_self rm)]

/-- Along the corner directions of one polygon, every corner tuple of the same
word has the same total projected length. -/
theorem sum_inner_eq_of_law {J : Fin (n + 1) → Finset Face} {X u z : Fin (n + 1) → Point}
    (hX : ∀ i, faces v (X i) = J i)
    (law : ∀ i, ∀ w : Point, (∀ f ∈ faces v (X i), ⟪grad v f, w⟫ = 0) →
      ⟪w, u (i - 1)⟫ = ⟪w, u i⟫)
    (hz : z ∈ closedWordPositions v J) :
    ∑ i, ⟪u i, z (i + 1) - z i⟫ = ∑ i, ⟪u i, X (i + 1) - X i⟫ := by
  have parts : ∀ d : Fin (n + 1) → Point,
      ∑ i, ⟪u i, d (i + 1) - d i⟫ = ∑ i, ⟪d i, u (i - 1) - u i⟫ := by
    intro d
    have h : ∑ i, ⟪u i, d (i + 1)⟫ = ∑ i, ⟪u (i - 1), d i⟫ := by
      refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    simp only [inner_sub_right, Finset.sum_sub_distrib, h]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have zero : ∑ i, ⟪z i - X i, u (i - 1) - u i⟫ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sub_right, law i (z i - X i) fun f hf => ?_, sub_self]
    have h1 : bary v f (z i) = 0 := (hz i (mem_univ i)).2 f (hX i ▸ hf)
    rw [← bary_sub v f (z i) (X i), h1, mem_faces.mp hf, sub_zero]
  have h := (parts fun i => z i - X i).trans zero
  have split : ∀ i, ⟪u i, z (i + 1) - X (i + 1) - (z i - X i)⟫ =
      ⟪u i, z (i + 1) - z i⟫ - ⟪u i, X (i + 1) - X i⟫ := by
    intro i
    rw [← inner_sub_right]
    congr 1
    abel
  simp only [split, Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

/-- Two polygons of period `L` with the same word have the same leg directions:
the corners of the second one are directed by the directions of the first. -/
theorem directedCorners_of_same_word {J : Fin (n + 1) → Finset Face}
    {X u X' u' : Fin (n + 1) → Point} (hX : ∀ i, faces v (X i) = J i)
    (hX' : ∀ i, faces v (X' i) = J i) (hu : ∀ i, ‖u i‖ = 1) (hu' : ∀ i, ‖u' i‖ = 1)
    (law : ∀ i, ∀ w : Point, (∀ f ∈ faces v (X i), ⟪grad v f, w⟫ = 0) →
      ⟪w, u (i - 1)⟫ = ⟪w, u i⟫)
    (law' : ∀ i, ∀ w : Point, (∀ f ∈ faces v (X' i), ⟪grad v f, w⟫ = 0) →
      ⟪w, u' (i - 1)⟫ = ⟪w, u' i⟫)
    (hm : X ∈ directedCorners v J u L) (hm' : X' ∈ directedCorners v J u' L) :
    X' ∈ directedCorners v J u L := by
  have norms : ∀ {Y w : Fin (n + 1) → Point}, (∀ i, ‖w i‖ = 1) →
      Y ∈ directedCorners v J w L →
      (∀ i, ‖Y (i + 1) - Y i‖ = legLength w Y i) ∧ ∑ i, ‖Y (i + 1) - Y i‖ = L := by
    intro Y w hw hY
    have h : ∀ i, ‖Y (i + 1) - Y i‖ = legLength w Y i := fun i => by
      rw [(hY.2.1 i).2, norm_smul, hw, mul_one, Real.norm_of_nonneg (hY.2.1 i).1]
    exact ⟨h, (Finset.sum_congr rfl fun i _ => h i).trans hY.2.2⟩
  have le : ∀ (w Y : Fin (n + 1) → Point), (∀ i, ‖w i‖ = 1) → ∀ i,
      ⟪w i, Y (i + 1) - Y i⟫ ≤ ‖Y (i + 1) - Y i‖ := fun w Y hw i => by
    have h := real_inner_le_norm (w i) (Y (i + 1) - Y i)
    rwa [hw, one_mul] at h
  have lower : L ≤ ∑ i, ‖X (i + 1) - X i‖ := by
    have h := sum_inner_eq_of_law (z := X) hX' law' hm.1
    have h' : ∑ i, ⟪u' i, X' (i + 1) - X' i⟫ = L := hm'.2.2
    rw [h'] at h
    exact h.symm.le.trans (Finset.sum_le_sum fun i _ => le u' X hu' i)
  have eqX : ∑ i, ‖X (i + 1) - X i‖ = L := (norms hu hm).2
  have proj : ∑ i, ⟪u i, X' (i + 1) - X' i⟫ = L :=
    (sum_inner_eq_of_law hX law hm'.1).trans hm.2.2
  have each : ∀ i, ⟪u i, X' (i + 1) - X' i⟫ = ‖X' (i + 1) - X' i‖ := by
    have h := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => le u X' hu i).mp
      (proj.trans (norms hu' hm').2.symm)
    exact fun i => h i (Finset.mem_univ i)
  have dir : ∀ i, X' (i + 1) - X' i = ‖X' (i + 1) - X' i‖ • u i := by
    intro i
    have h := (inner_eq_norm_mul_iff_real (x := u i) (y := X' (i + 1) - X' i)).mp
      (by rw [hu, one_mul]; exact each i)
    rw [hu, one_smul] at h
    exact h.symm
  refine ⟨hm'.1, fun i => ⟨?_, ?_⟩, proj⟩
  · rw [legLength, each]
    exact norm_nonneg _
  · rw [legLength, each]
    exact dir i

/-- The rays of one contact word lie in one compact connected set of rays, so the
connected components of the ray space form a finite cover, closed under
reversal. -/
theorem nonempty_reversedComponentCover_of_polygonalRays (hv : AffineIndependent ℝ v)
    (hL : 0 < L) (poly : PolygonalRays v L n) : Nonempty (ReversedComponentCover v L) := by
  classical
  let Good : (Fin (n + 1) → Finset Face) → Prop := fun J =>
    ∃ X u : Fin (n + 1) → Point, (∀ i, faces v (X i) = J i) ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ i, ∀ w : Point, (∀ f ∈ faces v (X i), ⟪grad v f, w⟫ = 0) →
        ⟪w, u (i - 1)⟫ = ⟪w, u i⟫) ∧
      X ∈ directedCorners v J u L
  have family : ∀ J : {J // Good J}, ∃ C : Set Path, IsCompact C ∧ IsConnected C ∧
      C ⊆ rays v L ∧ ∀ y ∈ rays v L, ∀ X' u' : Fin (n + 1) → Point,
        (∀ i, faces v (X' i) = J.val i) → (∀ i, ‖u' i‖ = 1) →
        (∀ i, ∀ w : Point, (∀ f ∈ faces v (X' i), ⟪grad v f, w⟫ = 0) →
          ⟪w, u' (i - 1)⟫ = ⟪w, u' i⟫) →
        X' ∈ directedCorners v J.val u' L →
        (∃ s ∈ Icc 0 L, ∀ t, y t = polygonLoop L u' X' (t + s)) → y ∈ C := by
    rintro ⟨J, X, u, hX, hu, law, hm⟩
    have lawJ : ∀ i, ∀ w : Point, (∀ f ∈ J i, ⟪grad v f, w⟫ = 0) →
        ⟪w, u (i - 1)⟫ = ⟪w, u i⟫ := fun i w hw => law i w (by rwa [hX])
    have : CompactSpace (directedCorners v J u L) :=
      isCompact_iff_compactSpace.mp (isCompact_directedCorners hv J u L)
    have : ConnectedSpace (directedCorners v J u L) :=
      isConnected_iff_connectedSpace.mp
        ((convex_directedCorners v J u L).isConnected ⟨X, hm⟩)
    have : CompactSpace (Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : ConnectedSpace (Icc (0 : ℝ) L) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc hL.le)
    have joint : Continuous fun q : (directedCorners v J u L × Icc (0 : ℝ) L) × ℝ =>
        polygonLoop L u q.1.1.val (q.2 + q.1.2.val) :=
      continuous_polygonLoop_directed.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    let F : directedCorners v J u L × Icc (0 : ℝ) L → Path := fun p =>
      ⟨fun t => polygonLoop L u p.1.val (t + p.2.val),
        joint.comp (continuous_const.prodMk continuous_id)⟩
    have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F joint
    refine ⟨range F, isCompact_range hF, isConnected_range hF, ?_, ?_⟩
    · rintro _ ⟨⟨z, s⟩, rfl⟩
      obtain ⟨y, hy, hray⟩ := exists_periodicRay_of_directedCorners hL hu lawJ z.property
      have e : F (z, s) = shiftPath y s.val := by
        apply ContinuousMap.ext
        intro t
        exact (congrFun hy (t + s.val)).symm
      rw [e]
      exact periodicRay_shiftPath hray s.val
    · rintro y _ X' u' hX' hu' law' hm' ⟨s, hs, hys⟩
      have h := directedCorners_of_same_word hX hX' hu hu' law law' hm hm'
      have same : ∀ i, legLength u' X' i • u' i = legLength u X' i • u i := fun i =>
        (hm'.2.1 i).2.symm.trans (h.2.1 i).2
      have len : ∀ i, legLength u' X' i = legLength u X' i := fun i => by
        have e := congrArg (‖·‖) (same i)
        simpa only [norm_smul, hu, hu', mul_one, Real.norm_of_nonneg (hm'.2.1 i).1,
          Real.norm_of_nonneg (h.2.1 i).1] using e
      have times : ∀ k, elapsed u' X' k = elapsed u X' k := fun k =>
        Finset.sum_congr rfl fun j _ => len _
      have point : ∀ t, polygonPoint u' X' t = polygonPoint u X' t := by
        intro t
        refine congrArg (X' 0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
        rw [times, ← len]
        rcases (hm'.2.1 i).1.eq_or_lt with e | pos
        · have z0 : ramp (legLength u' X' i) (t - elapsed u X' i.val) = 0 := by
            rw [← e]
            exact max_eq_left (min_le_right _ _)
          rw [z0, zero_smul, zero_smul]
        have e := same i
        rw [← len] at e
        rw [smul_right_injective Point pos.ne' e]
      refine ⟨(⟨X', h⟩, ⟨s, hs⟩), ?_⟩
      apply ContinuousMap.ext
      intro t
      change polygonLoop L u X' (t + s) = y t
      rw [hys]
      exact (point _).symm
  choose C compact connected subset mem using family
  have rev : ∀ y ∈ rays v L, reversePath y ∈ rays v L := fun y hy =>
    (periodicRayTimeSymmetry v L y hy).2
  refine nonempty_reversedComponentCover (Finset.univ.image C) ?_ ?_ ?_ ?_ rev
  · intro A hA
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hA
    exact compact J
  · intro A hA
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hA
    exact connected J
  · intro A hA
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hA
    exact subset J
  · intro y hy
    obtain ⟨X, u, hu, law, hm, hs⟩ := exists_corners hy hL poly
    have good : Good fun i => faces v (X i) := ⟨X, u, fun _ => rfl, hu, law, hm⟩
    exact ⟨C ⟨_, good⟩, Finset.mem_image_of_mem C (Finset.mem_univ _),
      mem ⟨_, good⟩ y hy X u (fun _ => rfl) hu law hm hs⟩

/-- If up to the first active time the periodic rays of each period are polygons
with a bounded number of legs, then they form finitely many disjoint compact
carriers. -/
theorem finiteCarriers_of_polygonalRays
    (bound : ∀ v : Fin 4 → Point, AffineIndependent ℝ v → WaveShape v →
      ∀ L : ℝ, 0 < L → (L : WithTop ℝ) ≤ firstActive v → ∃ n, PolygonalRays v L n) :
    FiniteCarriers := by
  intro v hv hshape L hL hle
  obtain ⟨n, poly⟩ := bound v hv hshape L hL hle
  obtain ⟨C⟩ := nonempty_reversedComponentCover_of_polygonalRays hv hL poly
  exact carriers_finite_of_reversedComponentCover C

end HearingTetrahedra.Wave.PeriodicTrace
