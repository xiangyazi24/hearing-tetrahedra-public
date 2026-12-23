import HearingTetrahedra.Wave.RowEvaluation.BandTransfer

/-!
# Neighbouring rays use the same images

Two closed rays that pass a mark in the interior with the same velocity and at nearby points stay
translates of each other in the unfolded picture. The motions of the gaps of the second ray are
those of the first ray up to motions of the groups of the marks.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point}

/-- The motion moves the line through `a` with velocity `d` onto the line through `b` with
velocity `e`. -/
def Carries (N : Point ≃ᵃⁱ[ℝ] Point) (a d b e : Point) : Prop :=
  N a = b ∧ N.linearIsometryEquiv d = e

/-- A motion moves a displaced line onto a displaced line. -/
theorem Carries.displace {N : Point ≃ᵃⁱ[ℝ] Point} {a d b e : Point} (h : Carries N a d b e)
    (w : Point) : Carries N (a + w) d (b + N.linearIsometryEquiv w) e :=
  ⟨by rw [motion_add, h.1], h.2⟩

/-- The motion of a point of the line. -/
theorem Carries.apply {N : Point ≃ᵃⁱ[ℝ] Point} {a d b e : Point} (h : Carries N a d b e) (s : ℝ) :
    N (a + s • d) = b + s • e := by
  rw [motion_add, map_smul, h.1, h.2]

/-- The motion of a later point of the line. -/
theorem Carries.shift {N : Point ≃ᵃⁱ[ℝ] Point} {a d b e : Point} (h : Carries N a d b e) (s : ℝ) :
    Carries N (a + s • d) d (b + s • e) e := ⟨h.apply s, h.2⟩

/-- Composition. -/
theorem Carries.trans {N P : Point ≃ᵃⁱ[ℝ] Point} {a d b e c f : Point} (h : Carries N a d b e)
    (h' : Carries P b e c f) : Carries (P * N) a d c f :=
  ⟨by change P (N a) = c; rw [h.1, h'.1],
    by change P.linearIsometryEquiv (N.linearIsometryEquiv d) = f; rw [h.2, h'.2]⟩

/-- The inverse motion. -/
theorem Carries.symm {N : Point ≃ᵃⁱ[ℝ] Point} {a d b e : Point} (h : Carries N a d b e) :
    Carries N⁻¹ b e a d := by
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    exact N.symm_apply_apply a
  · rw [← h.2]
    exact N.linearIsometryEquiv.symm_apply_apply d

/-- The line enters the open tetrahedron at arbitrarily small times. -/
def Enters (v : Fin 4 → Point) (x d : Point) : Prop :=
  ∃ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k (x + s • d)

/-- Two motions of a group that move one line onto a line that enters the tetrahedron are equal. -/
theorem ChartBall.eq_of_carries (hv : AffineIndependent ℝ v) {q : Point} {R : ℝ}
    (h : ChartBall v q R) {M N : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v q)) (hN : N ∈ contactGroup v (contactFaces v q))
    {a d b e : Point} (h1 : Carries M a d b e) (h2 : Carries N a d b e) (he : Enters v b e) :
    M = N := by
  obtain ⟨s, hs⟩ := he.exists
  refine h.eq_of_apply_eq hv hM hN (x := a + s • d) ?_ fun k _ => ?_
  · rw [h1.apply, h2.apply]
  · rw [h2.apply]
    exact hs k

/-- A motion of the group of a ball that moves a line through a smaller ball onto a line that
enters the tetrahedron belongs to the group of the smaller ball. -/
theorem ChartBall.mem_of_carries (hv : AffineIndependent ℝ v) {p q : Point} {r R : ℝ}
    (hr : 0 < r) (hp : ChartBall v p r) (hq : ChartBall v q R)
    (hsub : Metric.ball p r ⊆ Metric.ball q R) {N : Point ≃ᵃⁱ[ℝ] Point}
    (hN : N ∈ contactGroup v (contactFaces v q)) {a d b e : Point} (h : Carries N a d b e)
    (ha : a ∈ Metric.ball p r) (he : Enters v b e) : N ∈ contactGroup v (contactFaces v p) := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), a + s • d ∈ Metric.ball p r := by
    have hc : Continuous fun s : ℝ => a + s • d := by fun_prop
    refine nhdsWithin_le_nhds (hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds ?_))
    simpa using ha
  obtain ⟨s, hs, hball⟩ := (he.and_eventually h1).exists
  obtain ⟨⟨M, hM, hMx⟩, -⟩ := hp.fold_spec hv (a + s • d)
  have h2 : fold v q (a + s • d) = N (a + s • d) :=
    hq.fold_eq hv hN fun k _ => by rw [h.apply]; exact (hs k).le
  have h3 : N = M := by
    refine (hq.eq_of_apply_eq hv (contactGroup_mono v (hq.faces_subset hr hsub) hM) hN
      (x := a + s • d) ?_ fun k _ => ?_).symm
    · rw [hMx, ← ChartBall.fold_eq_fold hv hr hp hq hsub hball, h2]
    · rw [h.apply]
      exact hs k
  exact h3 ▸ hM

/-- The balls of the marks and of the gaps of a cyclic tuple. -/
structure TupleBalls (v : Fin 4 → Point) {m : ℕ} (p : Fin (m + 1) → Point) (r : Fin (m + 1) → ℝ)
    (q : Fin (m + 1) → Point) (R : Fin (m + 1) → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ j, 0 < r j
  /-- The balls of the marks have charts. -/
  mark : ∀ j, ChartBall v (p j) (r j)
  /-- The balls of the gaps have charts. -/
  gap : ∀ j, ChartBall v (q j) (R j)
  /-- A mark lies in the ball of the next gap. -/
  here : ∀ j, Metric.ball (p j) (r j) ⊆ Metric.ball (q j) (R j)
  /-- A mark lies in the ball of the previous gap. -/
  next : ∀ j, Metric.ball (p (j + 1)) (r (j + 1)) ⊆ Metric.ball (q j) (R j)

variable {m : ℕ} {p q : Fin (m + 1) → Point} {r R : Fin (m + 1) → ℝ}

/-- A cyclic system of motions of the gaps that joins the lines at the marks. -/
structure CyclicChain (v : Fin 4 → Point) (q : Fin (m + 1) → Point) (x d : Fin (m + 1) → Point)
    (t : Fin (m + 1) → ℝ) (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The velocities are unit vectors. -/
  unit : ∀ j, ‖d j‖ = 1
  /-- The motions belong to the groups of the gaps. -/
  mem : ∀ j, M j ∈ contactGroup v (contactFaces v (q j))
  /-- The next line is moved onto the continuation of the line. -/
  carries : ∀ j, Carries (M j) (x (j + 1)) (d (j + 1)) (x j + t j • d j) (d j)

/-- The group without mirrors is trivial. -/
theorem eq_one_of_mem_empty {M : Point ≃ᵃⁱ[ℝ] Point} (h : M ∈ contactGroup v ∅) : M = 1 := by
  have h4 : contactGroup v ∅ = ⊥ := by
    rw [contactGroup]
    simp
  rwa [h4, Subgroup.mem_bot] at h

/-- **Neighbouring closed rays use the same images.** The second chain starts, at the mark `a`
without mirrors, with the same velocity as the first chain and near it. Then its lines are images
of displaced lines of the first chain, and its motions are those of the first chain up to motions
of the marks. -/
theorem CyclicChain.exists_compare (hv : AffineIndependent ℝ v) (hB : TupleBalls v p r q R)
    {x d x' d' : Fin (m + 1) → Point} {t t' : Fin (m + 1) → ℝ}
    {M M' : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} (h : CyclicChain v q x d t M)
    (h' : CyclicChain v q x' d' t' M') (hent : ∀ j, Enters v (x' j) (d' j)) {a : Fin (m + 1)}
    (ha : contactFaces v (p a) = ∅) (hda : d' a = d a) {κ : ℝ}
    (hκ : ‖x' a - x a‖ + ∑ j, |t' j - t j| ≤ κ)
    (hroom : ∀ j, ∀ w : Point, ‖w‖ ≤ κ → x j + w ∈ Metric.ball (p j) (r j)) :
    ∃ (g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : Fin (m + 1) → Point),
      w a = x' a - x a ∧ g a = 1 ∧ (∀ j, g j ∈ contactGroup v (contactFaces v (p j))) ∧
      (∀ j, ‖w j‖ ≤ κ) ∧ (∀ j, Carries (g j) (x j + w j) (d j) (x' j) (d' j)) ∧
      ∀ j, M' j = g j * M j * (g (j + 1))⁻¹ ∧
        (M j).linearIsometryEquiv (w (j + 1)) = w j + (t' j - t j) • d j := by
  -- the comparison along the marks that follow `a`
  obtain ⟨J, hJ0, hJ1, hJm, hJb⟩ : ∃ J : ℕ → Fin (m + 1), J 0 = a ∧ (∀ i, J (i + 1) = J i + 1) ∧
      J (m + 1) = a ∧ ∀ j, J ((j - a : Fin (m + 1)) : ℕ) = j := by
    have h0 : Fin.ofNat (m + 1) 0 = 0 := rfl
    have h1 : Fin.ofNat (m + 1) (m + 1) = 0 := by
      apply Fin.ext
      simp
    have h2 (i : ℕ) : Fin.ofNat (m + 1) (i + 1) = Fin.ofNat (m + 1) i + 1 := by
      apply Fin.ext
      simp [Fin.val_add]
    have h3 (j : Fin (m + 1)) : Fin.ofNat (m + 1) (j : ℕ) = j := by
      apply Fin.ext
      simp
    refine ⟨fun i => a + Fin.ofNat (m + 1) i, ?_, fun i => ?_, ?_, fun j => ?_⟩
    · beta_reduce
      rw [h0, add_zero]
    · beta_reduce
      rw [h2, add_assoc]
    · beta_reduce
      rw [h1, add_zero]
    · beta_reduce
      rw [h3]
      abel
  obtain ⟨H, hH0, hH⟩ : ∃ H : ℕ → Point ≃ᵃⁱ[ℝ] Point, H 0 = 1 ∧
      ∀ i, H (i + 1) = (M' (J i))⁻¹ * H i * M (J i) :=
    ⟨fun n => Nat.rec 1 (fun i F => (M' (J i))⁻¹ * F * M (J i)) n, rfl, fun _ => rfl⟩
  obtain ⟨W, hW0, hW⟩ : ∃ W : ℕ → Point, W 0 = x' a - x a ∧
      ∀ i, W (i + 1) = (M (J i)).linearIsometryEquiv.symm
        (W i + (t' (J i) - t (J i)) • d (J i)) :=
    ⟨fun n => Nat.rec (x' a - x a) (fun i u => (M (J i)).linearIsometryEquiv.symm
      (u + (t' (J i) - t (J i)) • d (J i))) n, rfl, fun _ => rfl⟩
  have hsum : ∑ i ∈ Finset.range (m + 1), |t' (J i) - t (J i)| = ∑ j, |t' j - t j| := by
    rw [Finset.sum_range]
    refine (Equiv.sum_comp (Equiv.subRight a)
      fun i : Fin (m + 1) => |t' (J i) - t (J i)|).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Equiv.subRight_apply, hJb]
  have hnorm (i : ℕ) : ‖W i‖ ≤ ‖x' a - x a‖ + ∑ l ∈ Finset.range i, |t' (J l) - t (J l)| := by
    induction i with
    | zero => simp [hW0]
    | succ i ih =>
      rw [hW, LinearIsometryEquiv.norm_map, Finset.sum_range_succ, ← add_assoc]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      rw [norm_smul, h.unit, mul_one, Real.norm_eq_abs]
  have hsmall (i : ℕ) (hi : i ≤ m + 1) : ‖W i‖ ≤ κ := by
    refine (hnorm i).trans (le_trans ?_ hκ)
    rw [← hsum]
    gcongr
  have key (i : ℕ) (hi : i ≤ m + 1) :
      H i ∈ contactGroup v (contactFaces v (p (J i))) ∧
        Carries (H i) (x (J i) + W i) (d (J i)) (x' (J i)) (d' (J i)) := by
    induction i with
    | zero =>
      rw [hH0, hW0, hJ0]
      refine ⟨one_mem _, ?_, hda.symm⟩
      change x a + (x' a - x a) = x' a
      abel
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hs := hsmall _ hi
      rw [hJ1]
      set j : Fin (m + 1) := J i with hj
      have h3 : Carries (M j) (x (j + 1) + W (i + 1)) (d (j + 1))
          (x j + W i + t' j • d j) (d j) := by
        have h4 := (h.carries j).displace (W (i + 1))
        have h5 : (M j).linearIsometryEquiv (W (i + 1)) = W i + (t' j - t j) • d j := by
          rw [hW, LinearIsometryEquiv.apply_symm_apply]
        rw [h5] at h4
        convert h4 using 1
        module
      have h5 : Carries (H (i + 1)) (x (j + 1) + W (i + 1)) (d (j + 1)) (x' (j + 1))
          (d' (j + 1)) := by
        rw [hH, mul_assoc]
        exact (h3.trans (h2.shift (t' j))).trans (h'.carries j).symm
      refine ⟨?_, h5⟩
      refine ChartBall.mem_of_carries hv (hB.pos _) (hB.mark _) (hB.gap j) (hB.next j) ?_ h5
        (hroom _ _ hs) (hent _)
      rw [hH]
      exact mul_mem (mul_mem (inv_mem (h'.mem j))
        (contactGroup_mono v ((hB.gap j).faces_subset (hB.pos j) (hB.here j)) h1)) (h.mem j)
  have hHm : H (m + 1) = 1 := by
    have h1 := (key (m + 1) le_rfl).1
    rw [hJm, ha] at h1
    exact eq_one_of_mem_empty h1
  have hWm : W (m + 1) = W 0 := by
    have h1 := (key (m + 1) le_rfl).2.1
    rw [hJm, hHm] at h1
    have h2 : x a + W (m + 1) = x' a := h1
    rw [hW0, ← h2]
    abel
  -- the comparison is cyclic
  have hstep (j : Fin (m + 1)) :
      H ((j + 1 - a : Fin (m + 1)) : ℕ) = H (((j - a : Fin (m + 1)) : ℕ) + 1) ∧
      W ((j + 1 - a : Fin (m + 1)) : ℕ) = W (((j - a : Fin (m + 1)) : ℕ) + 1) := by
    have h1 : j + 1 - a = (j - a) + 1 := by abel
    rw [h1, Fin.val_add_one]
    split_ifs with h2
    · rw [h2, Fin.val_last, hHm, hWm]
      exact ⟨hH0, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hle (j : Fin (m + 1)) : ((j - a : Fin (m + 1)) : ℕ) ≤ m + 1 := (j - a).isLt.le
  refine ⟨fun j => H ((j - a : Fin (m + 1)) : ℕ), fun j => W ((j - a : Fin (m + 1)) : ℕ), ?_, ?_,
    fun j => ?_, fun j => hsmall _ (hle j), fun j => ?_, fun j => ⟨?_, ?_⟩⟩
  · simp only [sub_self, Fin.val_zero, hW0]
  · simp only [sub_self, Fin.val_zero, hH0]
  · have h1 := (key _ (hle j)).1
    rwa [hJb] at h1
  · have h1 := (key _ (hle j)).2
    rwa [hJb] at h1
  · beta_reduce
    rw [(hstep j).1, hH, hJb]
    group
  · beta_reduce
    rw [(hstep j).2, hW, hJb, LinearIsometryEquiv.apply_symm_apply]

end HearingTetrahedra.Wave.RowEvaluation
