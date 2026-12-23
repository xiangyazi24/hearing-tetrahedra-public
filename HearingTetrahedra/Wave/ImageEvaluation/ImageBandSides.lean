import HearingTetrahedra.Wave.ImageEvaluation.ImageBandPlanes
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The side of an active edge at a contact

No flight plane of the displaced rays meets an active edge. Going around a contact point, the
signed side of this edge with respect to the flight plane does not change.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {K : Set Path} {y : Path} {n : ℕ} {T : ℕ → ℝ}
  {d : ℕ → Point} {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- The orthogonal complement of two independent vectors is a line. -/
theorem finrank_orthogonal_pair {a b : Point} (h : LinearIndependent ℝ ![a, b]) :
    Module.finrank ℝ (Submodule.span ℝ (range ![a, b]))ᗮ = 1 := by
  have h1 := finrank_span_eq_card h
  have h2 := (Submodule.span ℝ (range ![a, b])).finrank_add_finrank_orthogonal
  rw [h1, Fintype.card_fin, finrank_euclideanSpace_fin] at h2
  omega

private theorem mem_orthogonal_pair {a b u : Point} (ha : ⟪a, u⟫ = 0) (hb : ⟪b, u⟫ = 0) :
    u ∈ (Submodule.span ℝ (range ![a, b]))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    fin_cases i <;> assumption
  | zero => exact inner_zero_left _
  | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul r _ _ h1 => rw [real_inner_smul_left, h1, mul_zero]

/-- Two vectors orthogonal to two independent vectors are proportional. -/
theorem exists_smul_of_orthogonal_pair {a b u x : Point}
    (h : LinearIndependent ℝ ![a, b]) (hu : u ≠ 0) (hau : ⟪a, u⟫ = 0) (hbu : ⟪b, u⟫ = 0)
    (hax : ⟪a, x⟫ = 0) (hbx : ⟪b, x⟫ = 0) : ∃ r : ℝ, x = r • u := by
  set W := (Submodule.span ℝ (range ![a, b]))ᗮ with hW
  have hne : (⟨u, mem_orthogonal_pair hau hbu⟩ : W) ≠ 0 := fun h0 =>
    hu (congrArg Subtype.val h0)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp (finrank_orthogonal_pair h)
    ⟨x, mem_orthogonal_pair hax hbx⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

/-- The gradients of two barycentric coordinates are independent. -/
theorem linearIndependent_grad_pair (hv : AffineIndependent ℝ v) {k l : Fin 4}
    (hkl : k ≠ l) : LinearIndependent ℝ ![grad v k, grad v l] := by
  have hg (k m i : Fin 4) : ⟪grad v k, v m - v i⟫ =
      (if k = m then 1 else 0) - (if k = i then 1 else 0) := by
    rw [← bary_sub, FourFacePaths.bary_vertex v hv, FourFacePaths.bary_vertex v hv]
  have htwo : ∀ k l : Fin 4, ∃ i : Fin 4, i ≠ k ∧ i ≠ l := by decide
  obtain ⟨i, hik, hil⟩ := htwo k l
  refine LinearIndependent.pair_iff.mpr fun s t hst => ⟨?_, ?_⟩
  · have h1 := congrArg (fun z => ⟪z, v k - v i⟫) hst
    simp only [inner_add_left, real_inner_smul_left, hg, inner_zero_left, if_neg hik.symm, if_neg hil.symm, if_neg hkl.symm] at h1
    simpa using h1
  · have h1 := congrArg (fun z => ⟪z, v l - v i⟫) hst
    simp only [inner_add_left, real_inner_smul_left, hg, inner_zero_left, if_neg hik.symm, if_neg hil.symm, if_neg hkl] at h1
    simpa using h1

/-- A vector with a product of signed distances positive at the two ends of an edge. -/
private theorem same_side_of_misses {ν a b q : Point}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ⟪ν, (1 - r) • a + r • b - q⟫ ≠ 0) :
    0 < ⟪ν, a - q⟫ * ⟪ν, b - q⟫ := by
  have he (r : ℝ) : ⟪ν, (1 - r) • a + r • b - q⟫ = (1 - r) * ⟪ν, a - q⟫ + r * ⟪ν, b - q⟫ := by
    rw [show (1 - r) • a + r • b - q = (1 - r) • (a - q) + r • (b - q) by module,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha := h 0 (left_mem_Icc.mpr zero_le_one)
  have hb := h 1 (right_mem_Icc.mpr zero_le_one)
  rw [he, sub_zero, one_mul, zero_mul, add_zero] at ha
  rw [he, sub_self, zero_mul, one_mul, zero_add] at hb
  refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) (mul_ne_zero ha hb).symm
  have hd : ⟪ν, a - q⟫ - ⟪ν, b - q⟫ ≠ 0 := fun h0 => by
    rw [sub_eq_zero.mp h0] at hneg
    exact absurd hneg (not_lt.mpr (mul_self_nonneg _))
  set r := ⟪ν, a - q⟫ / (⟪ν, a - q⟫ - ⟪ν, b - q⟫) with hr
  have hrI : r ∈ Icc (0 : ℝ) 1 := by
    rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : 0 < ⟪ν, a - q⟫ - ⟪ν, b - q⟫ := by linarith
      exact ⟨div_nonneg h1.le h3.le, (div_le_one h3).mpr (by linarith)⟩
    · have h3 : ⟪ν, a - q⟫ - ⟪ν, b - q⟫ < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos h1.le h3.le, (div_le_one_of_neg h3).mpr (by linarith)⟩
  refine h r hrI ?_
  rw [he, hr]
  field_simp
  ring

/-- Two orthogonal vectors with a third span the plane orthogonal to the third. -/
theorem exists_coords {a b ν : Point} (ha : a ≠ 0) (hb : b ≠ 0) (hν : ν ≠ 0)
    (hab : ⟪a, b⟫ = 0) (haν : ⟪a, ν⟫ = 0) (hbν : ⟪b, ν⟫ = 0) (u : Point) :
    ∃ α β γ : ℝ, u = α • a + β • b + γ • ν ∧ γ * ‖ν‖ ^ 2 = ⟪ν, u⟫ := by
  have hli : LinearIndependent ℝ ![a, b, ν] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i => ?_) fun i k hik => ?_
    · fin_cases i <;> assumption
    · have hba : ⟪b, a⟫ = 0 := by rwa [real_inner_comm]
      have hνa : ⟪ν, a⟫ = 0 := by rwa [real_inner_comm]
      have hνb : ⟪ν, b⟫ = 0 := by rwa [real_inner_comm]
      fin_cases i <;> fin_cases k <;> first
        | exact absurd rfl hik
        | assumption
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hu : u ∈ Submodule.span ℝ (range ![a, b, ν]) := hspan ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  rw [Fin.sum_univ_three] at hg
  change g 0 • a + g 1 • b + g 2 • ν = u at hg
  refine ⟨g 0, g 1, g 2, hg.symm, ?_⟩
  rw [← hg, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm a ν, real_inner_comm b ν, haν, hbν,
    real_inner_self_eq_norm_sq, mul_zero, mul_zero, zero_add, zero_add]

/-- A nonzero functional on the plane of coordinates for each index has a common point of
nonvanishing. -/
private theorem exists_ne_zero_all {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, f i ≠ 0 ∨ g i ≠ 0) : ∃ p : ℝ × ℝ, ∀ i ∈ s, p.1 * f i + p.2 * g i ≠ 0 := by
  have hfin : ((fun i => -f i / g i) '' (s : Set ι)).Finite := s.finite_toSet.image _
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  refine ⟨(1, t), fun i hi h0 => ?_⟩
  rw [one_mul] at h0
  rcases eq_or_ne (g i) 0 with hg | hg
  · rw [hg, mul_zero, add_zero] at h0
    exact (h i hi).elim (fun hf => hf h0) fun hg' => hg' hg
  · refine ht ⟨i, hi, ?_⟩
    change -f i / g i = t
    rw [div_eq_iff hg]
    linarith

/-- **The side of an active edge is kept at a contact.** Let no flight plane of the displaced rays
meet the edge between the vertices `a` and `b`. Then the signed side of the vertex `a` with
respect to the flight plane before a contact equals the side with respect to the flight plane
after it. -/
theorem side_kept (closed : ImageLawClosed) (h : SilentCarrier v L K) (hK : IsCompact K) (hy : y ∈ K)
    (hU : Unfolding v y L n T d M c) {j : ℕ} {s : ℝ} (hs : s ∈ Ioo (T j) (T (j + 1)))
    (hc : c j = y s) (hline : y s = y (T j) + (s - T j) • d j) {e n₀ : Point}
    (he : (holonomy M n).linearIsometryEquiv e = e) (he0 : e ≠ 0) (hn0 : n₀ ≠ 0)
    (hed : ⟪d 0, e⟫ = 0) (hnd : ⟪d 0, n₀⟫ = 0) (hne : ⟪e, n₀⟫ = 0)
    {a b : Fin 4} (hab : a ≠ b)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • v a + r • v b ∉ starts K)
    (hvert : ∀ i m : Fin 4, v i ∈ starts K → v m ∈ starts K → i = m) :
    0 < ⟪Unfolding.shiftAt M n₀ j, v a - c j⟫ *
      ⟪Unfolding.shiftAt M n₀ (j + 1), v a - c j⟫ := by
  have hv := h.independent
  set ej := Unfolding.shiftAt M e j with hej
  set ν := Unfolding.shiftAt M n₀ j with hνdef
  set J := contactFaces v (c j) with hJ
  obtain ⟨I, U, E, hch⟩ := hU.chart j
  have hcen := hU.center j
  have hfin := finite_contactGroup hch
  -- the three directions of the flight plane
  have hdj : (holonomy M j).linearIsometryEquiv (d j) = d 0 := hU.holonomy_dir j
  have hejj : (holonomy M j).linearIsometryEquiv ej = e :=
    (holonomy M j).linearIsometryEquiv.apply_symm_apply e
  have hνj : (holonomy M j).linearIsometryEquiv ν = n₀ :=
    (holonomy M j).linearIsometryEquiv.apply_symm_apply n₀
  have hde : ⟪d j, ej⟫ = 0 := by
    rw [← (holonomy M j).linearIsometryEquiv.inner_map_map, hdj, hejj, hed]
  have hdν : ⟪d j, ν⟫ = 0 := by
    rw [← (holonomy M j).linearIsometryEquiv.inner_map_map, hdj, hνj, hnd]
  have heν : ⟪ej, ν⟫ = 0 := by
    rw [← (holonomy M j).linearIsometryEquiv.inner_map_map, hejj, hνj, hne]
  have hej0 : ej ≠ 0 := fun h0 => he0 (by rw [← hejj, h0, map_zero])
  have hν0 : ν ≠ 0 := fun h0 => hn0 (by rw [← hνj, h0, map_zero])
  have hd0 : d j ≠ 0 := fun h0 => by
    have := hU.norm j
    rw [h0, norm_zero] at this
    exact one_ne_zero this.symm
  -- the linear functionals that cut out the chambers
  let w (p : ℝ × ℝ) : Point := p.1 • d j + p.2 • ej
  let lam (N : Point ≃ᵃⁱ[ℝ] Point) (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
    ⟪grad v k, N.linearIsometryEquiv (w p)⟫
  have hw0 (p : ℝ × ℝ) (hp : p ≠ 0) : w p ≠ 0 := by
    intro h0
    refine hp (Prod.ext ?_ ?_)
    · have h1 := congrArg (fun z => ⟪d j, z⟫) h0
      simp only [w, inner_add_right, real_inner_smul_right, hde, mul_zero, add_zero,
        inner_zero_right, real_inner_self_eq_norm_sq, hU.norm, one_pow, mul_one] at h1
      exact h1
    · have h1 := congrArg (fun z => ⟪ej, z⟫) h0
      simp only [w, inner_add_right, real_inner_smul_right, real_inner_comm (d j) ej, hde,
        mul_zero, zero_add, inner_zero_right, real_inner_self_eq_norm_sq] at h1
      exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hej0))
  have hbary (N : Point ≃ᵃⁱ[ℝ] Point) (hN : N ∈ contactGroup v J) (p : ℝ × ℝ) (k : Fin 4)
      (hk : k ∈ J) : bary v k (N (planePoint (c j) (d j) ej p)) = lam N k p := by
    have h1 : bary v k (c j) = 0 := by simpa [hJ, contactFaces] using hk
    rw [planePoint, motion_about hch hN, bary_add, h1, zero_add]
  have hlam_line (N : Point ≃ᵃⁱ[ℝ] Point) (k : Fin 4) (p p' : ℝ × ℝ) (t : ℝ) :
      lam N k (p + t • p') = lam N k p + t * lam N k p' := by
    have h1 : w (p + t • p') = w p + t • w p' := by
      simp only [w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      module
    simp only [lam, h1, map_add, map_smul, inner_add_right, real_inner_smul_right]
  -- the points of the flight before and after the contact
  have hTj : ∀ k, 0 < bary v k (y (T j)) := hU.inside j
  have hbefore : planePoint (c j) (d j) ej (-(s - T j), 0) = y (T j) := by
    rw [planePoint, hc, hline]
    module
  -- no chamber motion keeps the flight plane in a mirror
  have hnotmirror (N : Point ≃ᵃⁱ[ℝ] Point) (hN : N ∈ contactGroup v J) (k : Fin 4)
      (hk : k ∈ J) : ∃ p, lam N k p ≠ 0 := by
    by_contra! hcon
    set R := N⁻¹ * faceReflect v k * N with hR
    have hRmem : faceReflect v k ∈ contactGroup v J := Subgroup.subset_closure ⟨k, hk, rfl⟩
    have hRG : R ∈ contactGroup v J := mul_mem (mul_mem (inv_mem hN) hRmem) hN
    have hfix : R (y (T j)) = y (T j) := by
      have h1 : faceReflect v k (N (y (T j))) = N (y (T j)) := by
        refine faceReflect_of_bary_eq_zero hv k ?_
        rw [← hbefore, hbary N hN _ k hk]
        exact hcon _
      change N⁻¹ (faceReflect v k (N (y (T j)))) = _
      rw [h1]
      change (N⁻¹ * N) (y (T j)) = _
      rw [inv_mul_cancel]
      rfl
    have hopen : y (T j) ∈ openCone v (c j) := fun m _ => hTj m
    have h1 := motion_eq_one hv hch hcen hRG hopen (hfix.symm ▸ hopen)
    have h2 : faceReflect v k = 1 := by
      have h3 : faceReflect v k = N * R * N⁻¹ := by
        rw [hR]
        group
      rw [h3, h1, mul_one, mul_inv_cancel]
    have h4 : faceReflect v k (y (T j)) = y (T j) := by
      rw [h2]
      rfl
    have h5 := bary_faceReflect hv k (y (T j))
    rw [h4] at h5
    linarith [hTj k]
  -- the chambers entered by the flight plane
  let G : Set (Point ≃ᵃⁱ[ℝ] Point) :=
    {N | N ∈ contactGroup v J ∧ ∃ p, ∀ k ∈ J, 0 < lam N k p}
  let A (N : Point ≃ᵃⁱ[ℝ] Point) : Set (ℝ × ℝ) := {p | ∀ k ∈ J, 0 ≤ lam N k p}
  have hGfin : G.Finite := hfin.subset fun N hN => hN.1
  have hAclosed (N : Point ≃ᵃⁱ[ℝ] Point) : IsClosed (A N) := by
    have h1 : A N = ⋂ k ∈ J, {p | 0 ≤ lam N k p} := by
      ext p
      simp [A]
    rw [h1]
    refine isClosed_biInter fun k _ => isClosed_le continuous_const ?_
    change Continuous fun p : ℝ × ℝ => ⟪grad v k, N.linearIsometryEquiv (p.1 • d j + p.2 • ej)⟫
    exact continuous_const.inner (N.linearIsometryEquiv.continuous.comp (by fun_prop))
  have hmem_A {N : Point ≃ᵃⁱ[ℝ] Point} (hN : N ∈ contactGroup v J) (p : ℝ × ℝ) :
      p ∈ A N ↔ N (planePoint (c j) (d j) ej p) ∈ closedCone v (c j) := by
    constructor
    · intro hp k hk
      rw [hbary N hN p k hk]
      exact hp k hk
    · intro hp k hk
      rw [← hbary N hN p k hk]
      exact hp k hk
  have hcover (p : ℝ × ℝ) : ∃ N ∈ G, p ∈ A N := by
    classical
    set F : Finset ((Point ≃ᵃⁱ[ℝ] Point) × Fin 4) := hfin.toFinset ×ˢ J with hF'
    obtain ⟨p₁, hp₁⟩ := exists_ne_zero_all F (fun x => lam x.1 x.2 (1, 0))
      (fun x => lam x.1 x.2 (0, 1)) (by
      rintro ⟨N, k⟩ hx
      obtain ⟨hN, hk⟩ := Finset.mem_product.mp hx
      obtain ⟨q, hq⟩ := hnotmirror N (hfin.mem_toFinset.mp hN) k hk
      by_contra! hcon
      refine hq ?_
      have h1 : q = (0 : ℝ × ℝ) + q.1 • (1, 0) + q.2 • (0, 1) := by
        ext <;> simp
      have h2 : lam N k 0 = 0 := by
        change ⟪grad v k, N.linearIsometryEquiv (w 0)⟫ = 0
        simp [w]
      rw [h1, hlam_line, hlam_line, h2, hcon.1, hcon.2]
      ring)
    have hp₁' : ∀ N ∈ contactGroup v J, ∀ k ∈ J, lam N k p₁ ≠ 0 := by
      intro N hN k hk
      have h1 := hp₁ (N, k) (Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hN, hk⟩)
      have h2 : p₁ = (0 : ℝ × ℝ) + p₁.1 • (1, 0) + p₁.2 • (0, 1) := by
        ext <;> simp
      have h3 : lam N k 0 = 0 := by
        change ⟪grad v k, N.linearIsometryEquiv (w 0)⟫ = 0
        simp [w]
      rw [h2, hlam_line, hlam_line, h3, zero_add]
      exact h1
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ N ∈ (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point)),
        ∀ k ∈ J, lam N k (p + t • p₁) ≠ 0 := by
      refine hfin.eventually_all.mpr fun N hN => (eventually_all_finset _).mpr fun k hk => ?_
      simp only [hlam_line]
      rcases eq_or_ne (lam N k p) 0 with h0 | h0
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        rw [h0, zero_add]
        exact mul_ne_zero (ne_of_gt ht) (hp₁' N hN k hk)
      · have h1 : Continuous fun t : ℝ => lam N k p + t * lam N k p₁ := by fun_prop
        refine nhdsWithin_le_nhds (h1.continuousAt.eventually_ne ?_)
        rwa [zero_mul, add_zero]
    have hfold : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ N ∈ (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point)),
        (N ∈ G ∧ p + t • p₁ ∈ A N) := by
      refine hev.mono fun t ht => ?_
      obtain ⟨⟨N, hN, hNz⟩, hf⟩ := fold_spec hv hch (planePoint (c j) (d j) ej (p + t • p₁))
      have h1 : p + t • p₁ ∈ A N := (hmem_A hN _).mpr (hNz ▸ hf)
      exact ⟨N, hN, ⟨hN, p + t • p₁, fun k hk => (h1 k hk).lt_of_ne' (ht N hN k hk)⟩, h1⟩
    have hfreq : ∃ N ∈ (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point)),
        ∃ᶠ t in 𝓝[>] (0 : ℝ), N ∈ G ∧ p + t • p₁ ∈ A N := by
      by_contra! hcon
      have h1 := hfin.eventually_all.mpr fun N hN => (hcon N hN).mono fun t ht => ht
      obtain ⟨t, ⟨N, hN, h2⟩, h3⟩ := (hfold.and h1).exists
      exact h3 N hN h2.1 h2.2
    obtain ⟨N, -, hN⟩ := hfreq
    obtain ⟨t, ht⟩ := hN.exists
    refine ⟨N, ht.1, (hAclosed N).mem_of_frequently_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (hN.mono fun t ht => ht.2) ?_⟩
    have h1 : Continuous fun t : ℝ => p + t • p₁ := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_smul, add_zero] at h2
  -- no chamber image of the edge meets the flight plane
  have hside (N : Point ≃ᵃⁱ[ℝ] Point) (hN : N ∈ G) :
      0 < ⟪ν, N⁻¹ (v a) - c j⟫ * ⟪ν, N⁻¹ (v b) - c j⟫ := by
    obtain ⟨hNm, p, hp⟩ := hN
    obtain ⟨t, ht, hvis⟩ := mem_starts_of_chamber closed h hK hy hU hs hc hline he hNm
      (p := p) (fun k hk => by rw [hbary N hNm p k hk]; exact hp k hk)
    refine same_side_of_misses fun r hr h0 => hF r hr ?_
    set x := (1 - r) • v a + r • v b with hx
    have hxin : ∀ k, 0 ≤ bary v k x := by
      intro k
      rw [hx, OrbitCover.bary_combination k (v a) (v b) (by ring), FourFacePaths.bary_vertex v hv, FourFacePaths.bary_vertex v hv]
      exact add_nonneg (mul_nonneg (by linarith [hr.2]) (by split <;> norm_num))
        (mul_nonneg hr.1 (by split <;> norm_num))
    have hNinv : N (N⁻¹ x) = x := by
      change (N * N⁻¹) x = x
      rw [mul_inv_cancel]
      rfl
    have haff : N⁻¹ x = (1 - r) • N⁻¹ (v a) + r • N⁻¹ (v b) := by
      have h1 := (N⁻¹).toAffineIsometry.toAffineMap.apply_lineMap (v a) (v b) r
      rwa [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h1
    -- the point of the edge as an image of a point of the plane
    set z := planePoint (c j) (d j) ej (t • p) with hz
    have h2 : ⟪ν, N⁻¹ x - z⟫ = 0 := by
      have h3 : N⁻¹ x - z = (N⁻¹ x - c j) - w (t • p) := by
        rw [hz, planePoint]
        change _ = _ - ((t • p).1 • d j + (t • p).2 • ej)
        abel
      have h4 : ⟪ν, w (t • p)⟫ = 0 := by
        simp only [w, inner_add_right, real_inner_smul_right, real_inner_comm (d j) ν,
          real_inner_comm ej ν, hdν, heν, mul_zero, add_zero]
      rw [h3, inner_sub_right, h4, sub_zero, haff]
      exact h0
    obtain ⟨α, β, γ, hu, hγ⟩ := exists_coords hd0 hej0 hν0 hde hdν heν (N⁻¹ x - z)
    rw [h2] at hγ
    have hγ0 : γ = 0 :=
      (mul_eq_zero.mp hγ).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν0))
    rw [hγ0, zero_smul, add_zero] at hu
    refine hvis x hxin α β ?_
    have h5 : x - N z = N.linearIsometryEquiv (N⁻¹ x - z) := by
      have h6 := N.map_vsub (N⁻¹ x) z
      rw [vsub_eq_sub, vsub_eq_sub, hNinv] at h6
      exact h6.symm
    rw [h5, hu, map_add, map_smul, map_smul]
  -- a point of the plane other than the contact lies on at most one face
  have hsingle (p : ℝ × ℝ) (hp : p ≠ 0) (N : Point ≃ᵃⁱ[ℝ] Point) (hN : N ∈ G) (hpA : p ∈ A N)
      {k l : Fin 4} (hk : k ∈ J) (hl : l ∈ J) (h1 : lam N k p = 0) (h2 : lam N l p = 0) :
      k = l := by
    by_contra hkl
    set u := N.linearIsometryEquiv (w p) with hu
    have hu0 : u ≠ 0 := fun h0 => hw0 p hp
      (N.linearIsometryEquiv.injective (h0.trans (map_zero _).symm))
    obtain ⟨⟨hNm, p', hp'⟩, -⟩ := And.intro hN trivial
    obtain ⟨t, ht, hvis⟩ := mem_starts_of_chamber closed h hK hy hU hs hc hline he hNm
      (p := p') (fun m hm => by rw [hbary N hNm p' m hm]; exact hp' m hm)
    -- the vertices of the edge lie on the line through the contact
    have hvm (m : Fin 4) (hmk : m ≠ k) (hml : m ≠ l) : v m ∈ starts K := by
      have hck : bary v k (c j) = 0 := by simpa [hJ, contactFaces] using hk
      have hcl : bary v l (c j) = 0 := by simpa [hJ, contactFaces] using hl
      have hg := linearIndependent_grad_pair hv hkl
      obtain ⟨r, hr⟩ : ∃ r : ℝ, v m - c j = r • u := by
        refine exists_smul_of_orthogonal_pair hg hu0 h1 h2 ?_ ?_
        · rw [← bary_sub, hck, FourFacePaths.bary_vertex v hv, if_neg hmk.symm, sub_zero]
        · rw [← bary_sub, hcl, FourFacePaths.bary_vertex v hv, if_neg hml.symm, sub_zero]
      have hmin : ∀ i, 0 ≤ bary v i (v m) := fun i => by
        rw [FourFacePaths.bary_vertex v hv]
        split <;> norm_num
      -- the image plane contains the line through the contact
      set x := N⁻¹ (v m) with hx
      have hνw (a : ℝ × ℝ) : ⟪ν, w a⟫ = 0 := by
        simp only [w, inner_add_right, real_inner_smul_right, real_inner_comm (d j) ν,
          real_inner_comm ej ν, hdν, heν, mul_zero, add_zero]
      have hνx : ⟪ν, x - planePoint (c j) (d j) ej (t • p')⟫ = 0 := by
        have h3 : x - planePoint (c j) (d j) ej (t • p') = (x - c j) - w (t • p') := by
          rw [planePoint]
          change _ = _ - ((t • p').1 • d j + (t • p').2 • ej)
          abel
        have h4 : N.linearIsometryEquiv (x - c j) = v m - c j := by
          have h6 := N.map_vsub x (c j)
          have h7 : N x = v m := by
            change (N * N⁻¹) (v m) = v m
            rw [mul_inv_cancel]
            rfl
          rwa [vsub_eq_sub, vsub_eq_sub, h7, motion_fixes hch hNm] at h6
        rw [h3, inner_sub_right, hνw, sub_zero,
          ← N.linearIsometryEquiv.inner_map_map, h4, hr, real_inner_smul_right, hu,
          N.linearIsometryEquiv.inner_map_map, hνw, mul_zero]
      obtain ⟨α, β, γ, hux, hγ⟩ := exists_coords hd0 hej0 hν0 hde hdν heν
        (x - planePoint (c j) (d j) ej (t • p'))
      rw [hνx] at hγ
      have hγ0 : γ = 0 :=
        (mul_eq_zero.mp hγ).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν0))
      rw [hγ0, zero_smul, add_zero] at hux
      refine hvis (v m) hmin α β ?_
      have h5 : v m - N (planePoint (c j) (d j) ej (t • p')) =
          N.linearIsometryEquiv (x - planePoint (c j) (d j) ej (t • p')) := by
        have h6 := N.map_vsub x (planePoint (c j) (d j) ej (t • p'))
        have h7 : N x = v m := by
          change (N * N⁻¹) (v m) = v m
          rw [mul_inv_cancel]
          rfl
        rw [vsub_eq_sub, vsub_eq_sub, h7] at h6
        exact h6.symm
      rw [h5, hux, map_add, map_smul, map_smul]
    have htwo : ∀ k l : Fin 4, k ≠ l → ∃ i m : Fin 4, i ≠ m ∧ i ≠ k ∧ i ≠ l ∧ m ≠ k ∧ m ≠ l := by
      decide
    obtain ⟨i, m, him, hik, hil, hmk, hml⟩ := htwo k l hkl
    exact him (hvert i m (hvm i hik hil) (hvm m hmk hml))
  -- the side is the same for all chambers
  have hsame (N N' : Point ≃ᵃⁱ[ℝ] Point) (hN : N ∈ G) (hN' : N' ∈ G) (p : ℝ × ℝ) (hp : p ≠ 0)
      (hpA : p ∈ A N) (hpA' : p ∈ A N') :
      0 < ⟪ν, N⁻¹ (v a) - c j⟫ * ⟪ν, N'⁻¹ (v a) - c j⟫ := by
    set q := N (planePoint (c j) (d j) ej p) with hq
    have hqc : q ∈ closedCone v (c j) := (hmem_A hN.1 p).mp hpA
    have hinv (F : Point ≃ᵃⁱ[ℝ] Point) (x : Point) : F⁻¹ (F x) = x := by
      change (F⁻¹ * F) x = x
      rw [inv_mul_cancel]
      rfl
    have hg : N' * N⁻¹ ∈ contactGroup v J := mul_mem hN'.1 (inv_mem hN.1)
    have hgq : (N' * N⁻¹) q = N' (planePoint (c j) (d j) ej p) := by
      change N' (N⁻¹ q) = _
      rw [hq, hinv]
    have hfix : (N' * N⁻¹) q = q :=
      motion_eq_self hv hch hcen hqc hg (hgq ▸ (hmem_A hN'.1 p).mp hpA')
    have hstab := mem_stabilizer hv hch hcen hqc hg hfix
    -- an end of the edge fixed by the stabilizer
    have hend : ∃ i : Fin 4, (i = a ∨ i = b) ∧ (N' * N⁻¹) (v i) = v i := by
      have hone : ∀ k ∈ J.filter (fun k => bary v k q = 0),
          ∀ l ∈ J.filter (fun k => bary v k q = 0), k = l := by
        intro k hk l hl
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
        rw [hq, hbary N hN.1 p k hk1] at hk2
        rw [hq, hbary N hN.1 p l hl1] at hl2
        exact hsingle p hp N hN hpA hk1 hl1 hk2 hl2
      obtain ⟨i, hi, hfixes⟩ : ∃ i : Fin 4, (i = a ∨ i = b) ∧
          ∀ k ∈ J.filter (fun k => bary v k q = 0), faceReflect v k (v i) = v i := by
        have hzero (i k : Fin 4) (hik : i ≠ k) : faceReflect v k (v i) = v i := by
          refine faceReflect_of_bary_eq_zero hv k ?_
          rw [FourFacePaths.bary_vertex v hv, if_neg (Ne.symm hik)]
        by_cases ha : ∃ k ∈ J.filter (fun k => bary v k q = 0), k = a
        · obtain ⟨k, hk, rfl⟩ := ha
          refine ⟨b, Or.inr rfl, fun l hl => ?_⟩
          rw [hone l hl k hk]
          exact hzero b k hab.symm
        · exact ⟨a, Or.inl rfl, fun k hk => hzero a k fun h0 => ha ⟨k, hk, h0.symm⟩⟩
      refine ⟨i, hi, ?_⟩
      have hall : ∀ g ∈ contactGroup v (J.filter fun k => bary v k q = 0), g (v i) = v i := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem F hF' =>
          obtain ⟨k, hk, rfl⟩ := hF'
          exact hfixes k hk
        | one => rfl
        | mul F F' _ _ hF₁ hF₂ => exact (congrArg F hF₂).trans hF₁
        | inv F _ hF₁ =>
          conv_lhs => rw [← hF₁]
          exact hinv F (v i)
      exact hall _ hstab
    obtain ⟨i, hi, hgi⟩ := hend
    have h1 : N'⁻¹ (v i) = N⁻¹ (v i) := by
      have h2 : N' (N⁻¹ (v i)) = v i := hgi
      conv_lhs => rw [← h2]
      exact hinv N' _
    rcases hi with rfl | rfl
    · rw [h1]
      refine mul_self_pos.mpr fun h0 => ?_
      have := hside N hN
      rw [h0, zero_mul] at this
      exact lt_irrefl _ this
    · have e1 := hside N hN
      have e2 := hside N' hN'
      rw [h1] at e2
      have h3 := mul_pos e1 e2
      have h4 : ⟪ν, N⁻¹ (v a) - c j⟫ * ⟪ν, N'⁻¹ (v a) - c j⟫ * ⟪ν, N⁻¹ (v i) - c j⟫ ^ 2 =
          ⟪ν, N⁻¹ (v a) - c j⟫ * ⟪ν, N⁻¹ (v i) - c j⟫ *
            (⟪ν, N'⁻¹ (v a) - c j⟫ * ⟪ν, N⁻¹ (v i) - c j⟫) := by ring
      exact pos_of_mul_pos_left (h4 ▸ h3) (sq_nonneg _)
  -- connectedness of the punctured plane
  let side (N : Point ≃ᵃⁱ[ℝ] Point) : ℝ := ⟪ν, N⁻¹ (v a) - c j⟫
  have hD : IsPreconnected ({0}ᶜ : Set (ℝ × ℝ)) := by
    refine (isPathConnected_compl_singleton_of_one_lt_rank ?_ 0).isConnected.isPreconnected
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self]
    norm_num
  -- the start and the end of the flight
  have h1G : (1 : Point ≃ᵃⁱ[ℝ] Point) ∈ G ∧ (-(s - T j), (0 : ℝ)) ∈ A 1 := by
    have h1 : ∀ k ∈ J, 0 < lam 1 k (-(s - T j), 0) := fun k hk => by
      rw [← hbary 1 (one_mem _) _ k hk, hbefore]
      exact hTj k
    exact ⟨⟨one_mem _, _, h1⟩, fun k hk => (h1 k hk).le⟩
  have hMj : (M j)⁻¹ ∈ contactGroup v J := inv_mem (hU.motion j)
  have hafter : (M j)⁻¹ (planePoint (c j) (d j) ej (T (j + 1) - s, 0)) = y (T (j + 1)) := by
    have h1 : planePoint (c j) (d j) ej (T (j + 1) - s, 0) = M j (y (T (j + 1))) := by
      rw [planePoint, hU.join, hc, hline]
      module
    rw [h1]
    change ((M j)⁻¹ * M j) (y (T (j + 1))) = _
    rw [inv_mul_cancel]
    rfl
  have hMG : (M j)⁻¹ ∈ G ∧ (T (j + 1) - s, (0 : ℝ)) ∈ A (M j)⁻¹ := by
    have h1 : ∀ k ∈ J, 0 < lam (M j)⁻¹ k (T (j + 1) - s, 0) := fun k hk => by
      rw [← hbary _ hMj _ k hk, hafter]
      exact hU.inside (j + 1) k
    exact ⟨⟨hMj, _, h1⟩, fun k hk => (h1 k hk).le⟩
  have hpos : 0 < side 1 * side (M j)⁻¹ := by
    let B (ε : ℝ) : Set (ℝ × ℝ) := ⋃ N ∈ {N | N ∈ G ∧ 0 < ε * side N}, A N
    have hBclosed (ε : ℝ) : IsClosed (B ε) :=
      (hGfin.subset fun N hN => hN.1).isClosed_biUnion fun N _ => hAclosed N
    have hsne (N) (hN : N ∈ G) : side N ≠ 0 := fun h0 => by
      have := hside N hN
      change 0 < side N * _ at this
      rw [h0, zero_mul] at this
      exact lt_irrefl _ this
    have hin : (-(s - T j), (0 : ℝ)) ∈ ({0}ᶜ : Set (ℝ × ℝ)) := fun h0 => by
      have := congrArg Prod.fst (mem_singleton_iff.mp h0)
      change -(s - T j) = 0 at this
      linarith [hs.1]
    have hout : (T (j + 1) - s, (0 : ℝ)) ∈ ({0}ᶜ : Set (ℝ × ℝ)) := fun h0 => by
      have := congrArg Prod.fst (mem_singleton_iff.mp h0)
      change T (j + 1) - s = 0 at this
      linarith [hs.2]
    by_contra hneg
    have h1 : side 1 * side (M j)⁻¹ < 0 :=
      lt_of_le_of_ne (not_lt.mp hneg) (mul_ne_zero (hsne 1 h1G.1) (hsne _ hMG.1))
    have h2 : ({0}ᶜ : Set (ℝ × ℝ)) ⊆ B (side 1) ∪ B (-side 1) := fun p _ => by
      obtain ⟨N, hN, hpA⟩ := hcover p
      rcases lt_or_gt_of_ne (mul_ne_zero (hsne 1 h1G.1) (hsne N hN)) with h3 | h3
      · exact Or.inr (mem_biUnion (show N ∈ {N | N ∈ G ∧ 0 < -side 1 * side N} from
          ⟨hN, by rw [neg_mul]; linarith⟩) hpA)
      · exact Or.inl (mem_biUnion (show N ∈ {N | N ∈ G ∧ 0 < side 1 * side N} from
          ⟨hN, h3⟩) hpA)
    have h4 := isPreconnected_closed_iff.mp hD (B (side 1)) (B (-side 1)) (hBclosed _)
      (hBclosed _) h2
      ⟨_, hin, mem_biUnion (show (1 : Point ≃ᵃⁱ[ℝ] Point) ∈ {N | N ∈ G ∧ 0 < side 1 * side N}
        from ⟨h1G.1, mul_self_pos.mpr (hsne 1 h1G.1)⟩) h1G.2⟩
      ⟨_, hout, mem_biUnion (show (M j)⁻¹ ∈ {N | N ∈ G ∧ 0 < -side 1 * side N}
        from ⟨hMG.1, by rw [neg_mul]; linarith⟩) hMG.2⟩
    obtain ⟨p, hp, hp1, hp2⟩ := h4
    simp only [B, mem_iUnion, exists_prop] at hp1 hp2
    obtain ⟨N, hN, hpN⟩ := hp1
    obtain ⟨N', hN', hpN'⟩ := hp2
    have h5 := hsame N N' hN.1 hN'.1 p hp hpN hpN'
    have h6 := mul_pos hN.2 hN'.2
    have h7 : side 1 * side N * (-side 1 * side N') = -(side 1 ^ 2 * (side N * side N')) := by
      ring
    rw [h7] at h6
    exact absurd h6 (not_lt.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) h5.le)))
  -- the side after the contact
  have h1 : side 1 = ⟪ν, v a - c j⟫ := rfl
  have h2 : side (M j)⁻¹ = ⟪Unfolding.shiftAt M n₀ (j + 1), v a - c j⟫ := by
    have h3 : (M j)⁻¹⁻¹ (v a) = M j (v a) := by rw [inv_inv]
    have h4 : M j (v a) - c j = (M j).linearIsometryEquiv (v a - c j) := by
      have h5 := (M j).map_vsub (v a) (c j)
      rw [vsub_eq_sub, vsub_eq_sub, motion_fixes hch (hU.motion j)] at h5
      exact h5.symm
    change ⟪ν, (M j)⁻¹⁻¹ (v a) - c j⟫ = _
    have h6 : ν = (M j).linearIsometryEquiv (Unfolding.shiftAt M n₀ (j + 1)) :=
      (Unfolding.shiftAt_turn (M := M) n₀ j).symm
    rw [h3, h4, h6, LinearIsometryEquiv.inner_map_map]
  rwa [h1, h2] at hpos

end HearingTetrahedra.Wave.ImageEvaluation
