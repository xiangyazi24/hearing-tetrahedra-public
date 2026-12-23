import HearingTetrahedra.Wave.ForbiddenTrace.StrictTurns
import HearingTetrahedra.Wave.ContactMesh.TurnLimitSamples

/-!
# Fine contact samplings without a strict turn converge to a path with affine turns

The nodes of a sampling are unrolled along the natural numbers, and the step function
which holds the last node before a time is nearly `1`-Lipschitz. Its limit along an
ultrafilter is a closed path through the marks. Vanishing turns say that
`‖x - a‖² - τ²` and `⟪e, x⟫` are affine functions of the node time on every window near
the chart origin `a`, and this passes to the limit without derivatives.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators RealInnerProductSpace Fin.NatCast Fin.CommRing
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ContactMesh

open PeriodicTrace ForbiddenArc
open ForbiddenTrace CutBox

/-- Node time of the unrolled cyclic sampling. -/
def nodeTime {n : ℕ} (z : MarkedPoint n) (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, z.2 (Nat.cast i : Fin (n+1))

/-- Node position of the unrolled cyclic sampling. -/
def nodePoint {n : ℕ} (z : MarkedPoint n) (l : ℕ) : Point := z.1 (Nat.cast l : Fin (n+1))

theorem nodeTime_succ {n : ℕ} (z : MarkedPoint n) (l : ℕ) :
    nodeTime z (l+1) = nodeTime z l + z.2 (Nat.cast l : Fin (n+1)) :=
  Finset.sum_range_succ _ _

private theorem cast_period {n : ℕ} (i : ℕ) : (Nat.cast (n+1+i) : Fin (n+1)) = (Nat.cast i : Fin (n+1)) := by
  rw [Nat.cast_add, Fin.natCast_self, zero_add]

theorem nodeTime_period {n : ℕ} (z : MarkedPoint n) (l : ℕ) :
    nodeTime z (n+1+l) = (∑ i, z.2 i) + nodeTime z l := by
  unfold nodeTime
  rw [Finset.sum_range_add]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun i => z.2 (Nat.cast i : Fin (n+1)))]
    exact Finset.sum_congr rfl fun i _ => by rw [Fin.cast_val_eq_self]
  · exact Finset.sum_congr rfl fun i _ => by rw [cast_period]

theorem nodePoint_period {n : ℕ} (z : MarkedPoint n) (l : ℕ) :
    nodePoint z (n+1+l) = nodePoint z l := by
  unfold nodePoint
  rw [cast_period]

theorem nodeTime_markTime {n : ℕ} (z : MarkedPoint n) (r : Fin (n+1)) :
    nodeTime z r.val = markTime z.2 r := by
  unfold nodeTime markTime
  rw [show Finset.range r.val = (Finset.Iio r).map Fin.valEmbedding by
    rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range], Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Fin.valEmbedding_apply, Fin.cast_val_eq_self]

section Sampling

variable {n : ℕ} {z : MarkedPoint n} (hpos : ∀ j, 0 < z.2 j)

include hpos

theorem nodeTime_mono : Monotone (nodeTime z) :=
  monotone_nat_of_le_succ fun l => by
    rw [nodeTime_succ]
    exact le_add_of_nonneg_right (hpos _).le

theorem exists_lt_nodeTime (t : ℝ) : ∃ l, t < nodeTime z (l+1) := by
  have hT : 0 < ∑ i, z.2 i := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hm (M : ℕ) : nodeTime z ((n+1) * M) = M * ∑ i, z.2 i := by
    induction M with
    | zero => simp [nodeTime]
    | succ M ih =>
        rw [Nat.mul_succ, add_comm, nodeTime_period, ih]
        push_cast
        ring
  obtain ⟨M, hM⟩ := exists_nat_gt (t / ∑ i, z.2 i)
  refine ⟨(n+1) * M, ?_⟩
  have h1 := (div_lt_iff₀ hT).mp hM
  rw [← hm] at h1
  exact h1.trans_le (nodeTime_mono hpos (Nat.le_succ _))

/-- The last node before a time. -/
def lastNode (t : ℝ) : ℕ := Nat.find (exists_lt_nodeTime hpos t)

theorem lt_nodeTime_lastNode (t : ℝ) : t < nodeTime z (lastNode hpos t + 1) :=
  Nat.find_spec (exists_lt_nodeTime hpos t)

theorem nodeTime_lastNode_le {t : ℝ} (ht : 0 ≤ t) : nodeTime z (lastNode hpos t) ≤ t := by
  rcases h : lastNode hpos t with _ | l
  · simpa [nodeTime] using ht
  · exact not_lt.mp (Nat.find_min (exists_lt_nodeTime hpos t)
      (show l < Nat.find (exists_lt_nodeTime hpos t) by
        change l < lastNode hpos t
        omega))

theorem lastNode_mono {s t : ℝ} (h : s ≤ t) : lastNode hpos s ≤ lastNode hpos t :=
  Nat.find_le (h.trans_lt (lt_nodeTime_lastNode hpos t))

theorem abs_nodeTime_lastNode_sub {η t : ℝ} (hη : ∀ j, z.2 j ≤ η) (ht : 0 ≤ t) :
    |nodeTime z (lastNode hpos t) - t| ≤ η := by
  have h1 := nodeTime_lastNode_le hpos ht
  have h2 := lt_nodeTime_lastNode hpos t
  rw [nodeTime_succ] at h2
  have h3 := hη (Nat.cast (lastNode hpos t) : Fin (n+1))
  have h4 := hpos (Nat.cast (lastNode hpos t) : Fin (n+1))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

omit hpos in
theorem dist_nodePoint_le (hc : ∀ j, dist (z.1 (j+1)) (z.1 j) ≤ z.2 j) {l l' : ℕ}
    (h : l ≤ l') : dist (nodePoint z l) (nodePoint z l') ≤ nodeTime z l' - nodeTime z l := by
  refine (dist_le_Ico_sum_of_dist_le (f := nodePoint z)
    (d := fun i => z.2 (Nat.cast i : Fin (n+1))) h (fun {i} _ _ => ?_)).trans_eq ?_
  · unfold nodePoint
    rw [Nat.cast_add_one, dist_comm]
    exact hc _
  · rw [Finset.sum_Ico_eq_sub _ h]
    rfl

theorem dist_lastNode_le (hc : ∀ j, dist (z.1 (j+1)) (z.1 j) ≤ z.2 j) {η u : ℝ}
    (hη : ∀ j, z.2 j ≤ η) (hu : 0 ≤ u) (l : ℕ) :
    dist (nodePoint z (lastNode hpos u)) (nodePoint z l) ≤ |u - nodeTime z l| + η := by
  have h1 : dist (nodePoint z (lastNode hpos u)) (nodePoint z l) ≤
      |nodeTime z (lastNode hpos u) - nodeTime z l| := by
    rcases le_total (lastNode hpos u) l with h | h
    · rw [abs_sub_comm]
      exact (dist_nodePoint_le hc h).trans (le_abs_self _)
    · rw [dist_comm]
      exact (dist_nodePoint_le hc h).trans (le_abs_self _)
  have h2 := abs_sub_le (nodeTime z (lastNode hpos u)) u (nodeTime z l)
  have h3 := abs_nodeTime_lastNode_sub hpos hη hu
  linarith

end Sampling

/-- Equal consecutive slopes on a window make a node function affine in the node time. -/
theorem affine_on_nodes {s τ g : ℕ → ℝ} (hs : ∀ l, 0 < s l) (hτ : ∀ l, τ (l+1) = τ l + s l)
    {A B : ℕ} (h : ∀ l, A ≤ l → l + 2 ≤ B →
      (g (l+1+1) - g (l+1)) / s (l+1) = (g (l+1) - g l) / s l) :
    ∀ l, A ≤ l → l ≤ B → g l = g A + (g (A+1) - g A) / s A * (τ l - τ A) := by
  set β := (g (A+1) - g A) / s A with hβ
  have hslope (i : ℕ) : A + i + 1 ≤ B →
      (g (A+i+1) - g (A+i)) / s (A+i) = β := by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
        intro hi
        have h1 := h (A+i) (by omega) (by omega)
        rw [show A+(i+1) = A+i+1 by omega, h1]
        exact ih (by omega)
  have hmain (i : ℕ) : A + i ≤ B → g (A+i) = g A + β * (τ (A+i) - τ A) := by
    induction i with
    | zero => simp
    | succ i ih =>
        intro hi
        have h1 := hslope i (by omega)
        rw [div_eq_iff (hs _).ne'] at h1
        have h2 := ih (by omega)
        rw [show A+(i+1) = A+i+1 by omega, hτ]
        linear_combination h1 + h2
  intro l hA hB
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hA
  exact hmain i hB

/-- A limit of functions affine in an approximate time is affine. -/
theorem affine_of_tendsto {f : Filter ℕ} [f.NeBot] {S : Set ℝ} {H T : ℕ → ℝ → ℝ}
    {h : ℝ → ℝ} (hH : ∀ t ∈ S, Tendsto (fun k => H k t) f (𝓝 (h t)))
    (hT : ∀ t ∈ S, Tendsto (fun k => T k t) f (𝓝 t))
    (haff : ∀ᶠ k in f, ∃ α β : ℝ, ∀ t ∈ S, H k t = α + β * T k t)
    {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) (hne : t₁ ≠ t₂) :
    ∃ α β : ℝ, ∀ t ∈ S, h t = α + β * t := by
  set β : ℝ := (h t₂ - h t₁) / (t₂ - t₁) with hβ
  refine ⟨h t₁ - β * t₁, β, fun t ht => ?_⟩
  have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden := (hT t₂ h2).sub (hT t₁ h1)
  have hβk : Tendsto (fun k => (H k t₂ - H k t₁) / (T k t₂ - T k t₁)) f (𝓝 β) :=
    ((hH t₂ h2).sub (hH t₁ h1)).div hden hd
  have hlim : Tendsto (fun k => H k t₁ +
      (H k t₂ - H k t₁) / (T k t₂ - T k t₁) * (T k t - T k t₁)) f
      (𝓝 (h t₁ + β * (t - t₁))) :=
    (hH t₁ h1).add (hβk.mul ((hT t ht).sub (hT t₁ h1)))
  have heq : (fun k => H k t) =ᶠ[f] fun k => H k t₁ +
      (H k t₂ - H k t₁) / (T k t₂ - T k t₁) * (T k t - T k t₁) := by
    filter_upwards [haff, hden.eventually_ne hd] with k hk hk0
    obtain ⟨a, b, hab⟩ := hk
    have e1 := hab t₁ h1
    have e2 := hab t₂ h2
    have e3 := hab t ht
    have hb : (H k t₂ - H k t₁) / (T k t₂ - T k t₁) = b := by
      rw [div_eq_iff hk0, e1, e2]
      ring
    rw [hb, e1, e3]
    ring
  have := tendsto_nhds_unique (hH t ht) (hlim.congr' heq.symm)
  rw [this]
  ring

variable {v : Fin 4 → Point}

private theorem mem_closure_openFaceModel (hv : AffineIndependent ℝ v) (J : Finset Face)
    {y : Point} (hy : y ∈ closedFaceModel v J) : y ∈ closure (openFaceModel v J) := by
  obtain ⟨p, hp⟩ := interior_nonempty hv
  have hp' := (mem_tetrahedronInterior_iff_bary hv p).mp hp
  let γ : ℝ → Point := fun t => y + t • (p - y)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 y) := by
    have h : Continuous γ := by fun_prop
    have h0 := h.tendsto 0
    have h1 : γ 0 = y := by simp [γ]
    rw [h1] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hγ ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht i hi
  have h1 := bary_sub (v := v) (i := i) (γ t) y
  have h2 := bary_sub (v := v) (i := i) p y
  have h3 : γ t - y = t • (p - y) := by simp [γ]
  rw [h3, real_inner_smul_right, ← h2] at h1
  have h4 : bary v i (γ t) = (1 - t) * bary v i y + t * bary v i p := by linear_combination h1
  rw [h4]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hy i hi))
    (mul_pos ht.1 (hp' i))

private theorem isClosed_closedFaceModel (J : Finset Face) :
    IsClosed (closedFaceModel v J) := by
  have h : closedFaceModel v J = ⋂ i ∈ J, {x | 0 ≤ bary v i x} := by
    ext x
    simp [closedFaceModel]
  rw [h]
  exact isClosed_biInter fun i _ => isClosed_le continuous_const (by unfold bary; fun_prop)

private theorem closure_openFaceModel (hv : AffineIndependent ℝ v) (J : Finset Face) :
    closure (openFaceModel v J) = closedFaceModel v J :=
  Subset.antisymm (closure_minimal (fun _ h i hi => (h i hi).le) (isClosed_closedFaceModel J))
    fun _ h => mem_closure_openFaceModel hv J h

private theorem closure_interior_eq (hv : AffineIndependent ℝ v) :
    closure (tetrahedronInterior v : Set Point) = {x | Inside v x} := by
  have h1 : (tetrahedronInterior v : Set Point) = openFaceModel v Finset.univ := by
    ext x
    change x ∈ tetrahedronInterior v ↔ _
    rw [mem_tetrahedronInterior_iff_bary hv]
    simp [openFaceModel]
  have h2 : closedFaceModel v Finset.univ = {x | Inside v x} := by
    ext x
    simp [closedFaceModel, Inside]
  rw [h1, closure_openFaceModel hv, h2]

private theorem chart_ball (hv : AffineIndependent ℝ v) (c : TetraCone v) {q : Point}
    {h : ℝ} (hq : dist q c.origin + h ≤ c.radius) :
    closure (tetrahedronInterior v : Set Point) ∩ Metric.closedBall q h =
      closure (c.opens : Set Point) ∩ Metric.closedBall q h := by
  have hsub : Metric.closedBall q h ⊆ Metric.closedBall c.origin c.radius :=
    Metric.closedBall_subset_closedBall' (by linarith)
  have h2 : closure (c.opens : Set Point) = closedFaceModel v (faces v c.origin) :=
    closure_openFaceModel hv _
  rw [closure_interior_eq hv, h2]
  ext x
  exact and_congr_left fun hx => c.inside_iff (hsub hx)

/-- Fine contact samplings of tuples of a compact set without a strict turn have a limit
path with locally affine turns. -/
theorem turnLimit : TurnLimit := by
  intro v hv m K hK hKpos y n z hy hs hd hct hr
  have hpos (k : ℕ) (j) : 0 < (z k).2 j := (hd k j).1
  have hmesh (k : ℕ) (j) : (z k).2 j ≤ 1 / ((k:ℝ)+1) := (hd k j).2
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hη : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hlimit {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) (f : ℕ → X)
      (hf : ∀ k, f k ∈ S) : ∃ a ∈ S, Tendsto f U (𝓝 a) := by
    obtain ⟨a, ha, h⟩ := hS.ultrafilter_le_nhds (U.map f)
      (le_principal_iff.mpr (show f ⁻¹' S ∈ (U : Filter ℕ) from univ_mem' hf))
    exact ⟨a, ha, h⟩
  -- the limit of the marked tuples
  obtain ⟨w', hw'K, hw'⟩ := hlimit (isCompact_swapSet hK) y hy
  let w : DelayPosition m := (w'.2, w'.1)
  have hwK : w ∈ K := hw'K
  have hwpos : ∀ i, 0 < w.1 i := hKpos w hwK
  set T : ℝ := ∑ i, w.1 i with hTdef
  have hT : 0 < T := Finset.sum_pos (fun i _ => hwpos i) Finset.univ_nonempty
  have hTk : Tendsto (fun k => ∑ i, (z k).2 i) U (𝓝 T) := by
    have h : Continuous fun q : MarkedPoint m => ∑ i, q.2 i := by fun_prop
    exact ((h.tendsto w').comp hw').congr fun k => (HearingTetrahedra.Wave.ContactMesh.Samples.sum_delays (hs k)).symm
  -- the limit path on nonnegative times
  have hin (k l : ℕ) : Inside v (nodePoint (z k) l) := by
    have h := (hct k).1 (Nat.cast l : Fin (n k+1))
    rw [closure_interior_eq hv] at h
    exact h
  have hX (t : ℝ) : ∃ a ∈ {x | Inside v x},
      Tendsto (fun k => nodePoint (z k) (lastNode (hpos k) t)) U (𝓝 a) :=
    hlimit (ForbiddenTrace.isCompact_inside hv) _ fun k => hin k _
  choose X hXin hX using hX
  have hcontact (k : ℕ) := (hct k).2
  have hdist (s t : ℝ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) : dist (X s) (X t) ≤ |s - t| := by
    have h1 := (hX s).dist (hX t)
    have h2 : Tendsto (fun k : ℕ => |s - t| + 1/((k:ℝ)+1) + 1/((k:ℝ)+1)) U (𝓝 |s - t|) := by
      simpa using (hη.const_add |s-t|).add hη
    refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
    have h3 := dist_lastNode_le (hpos k) (hcontact k) (hmesh k) hs0 (lastNode (hpos k) t)
    have h4 := abs_nodeTime_lastNode_sub (hpos k) (hmesh k) ht0
    have h5 := abs_sub_le s t (nodeTime (z k) (lastNode (hpos k) t))
    rw [abs_sub_comm] at h4
    linarith
  have hperX (t : ℝ) (ht : 0 ≤ t) : X (t + T) = X t := by
    have h1 := (hX (t+T)).dist (hX t)
    have h2 : Tendsto (fun k : ℕ => |T - ∑ i, (z k).2 i| + 1/((k:ℝ)+1) + 1/((k:ℝ)+1))
        U (𝓝 0) := by
      have h := ((hTk.const_sub T).abs.add hη).add hη
      simpa using h
    have h3 : dist (X (t+T)) (X t) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
      set l := lastNode (hpos k) t
      have h4 := dist_lastNode_le (hpos k) (hcontact k) (hmesh k)
        (show 0 ≤ t + T by linarith) (n k + 1 + l)
      rw [nodePoint_period, nodeTime_period] at h4
      have h5 := abs_nodeTime_lastNode_sub (hpos k) (hmesh k) ht
      have h6 := abs_sub_le (t + T) (t + ∑ i, (z k).2 i) (∑ i, (z k).2 i + nodeTime (z k) l)
      have h7 : |t + T - (t + ∑ i, (z k).2 i)| = |T - ∑ i, (z k).2 i| := by ring_nf
      have h8 : |t + ∑ i, (z k).2 i - (∑ i, (z k).2 i + nodeTime (z k) l)| =
          |nodeTime (z k) l - t| := by
        rw [abs_sub_comm]
        ring_nf
      linarith
    exact dist_le_zero.mp h3
  have hperN (M : ℕ) (t : ℝ) (ht : 0 ≤ t) : X (t + M * T) = X t := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Nat.cast_add_one, add_mul, one_mul, ← add_assoc,
          hperX _ (add_nonneg ht (by positivity)), ih]
  -- the periodic extension
  have hshift (t : ℝ) : ∃ M : ℕ, 0 ≤ t + M * T := by
    obtain ⟨M, hM⟩ := exists_nat_gt (-t / T)
    refine ⟨M, ?_⟩
    have := (div_lt_iff₀ hT).mp hM
    linarith
  choose M hM using hshift
  let x : ℝ → Point := fun t => X (t + M t * T)
  have hx (t : ℝ) (N : ℕ) (hN : 0 ≤ t + N * T) : x t = X (t + N * T) := by
    have h1 := hperN N _ (hM t)
    have h2 := hperN (M t) _ hN
    change X (t + M t * T) = _
    rw [← h1, ← h2]
    congr 1
    ring
  have hx0 (t : ℝ) (ht : 0 ≤ t) : x t = X t := by
    have := hx t 0 (by simpa using ht)
    simpa using this
  have hmono (t : ℝ) (N : ℕ) (h : M t ≤ N) : 0 ≤ t + N * T :=
    (hM t).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hT.le))
  have hLip : LipschitzWith 1 x := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have hs0 := hmono s (max (M s) (M t)) (le_max_left _ _)
    have ht0 := hmono t (max (M s) (M t)) (le_max_right _ _)
    rw [hx s _ hs0, hx t _ ht0, NNReal.coe_one, one_mul, Real.dist_eq]
    refine (hdist _ _ hs0 ht0).trans_eq ?_
    rw [add_sub_add_right_eq_sub]
  have hper : Function.Periodic x T := by
    intro t
    have h1 := hmono t (max (M t) (M (t+T))) (le_max_left _ _)
    have h2 := hmono (t+T) (max (M t) (M (t+T))) (le_max_right _ _)
    rw [hx _ _ h1, hx _ _ h2, show t + T + (max (M t) (M (t+T)) : ℕ) * T =
      (t + (max (M t) (M (t+T)) : ℕ) * T) + T by ring]
    exact hperX _ h1
  have hxin (t : ℝ) : Inside v (x t) := hXin _
  have hmarks (i : Fin (m+1)) :
      x (∑ j ∈ Finset.univ.filter (fun j => j < i), w.1 j) = w.2 i := by
    set W : ℝ := ∑ j ∈ Finset.univ.filter (fun j => j < i), w.1 j with hW
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => (hwpos j).le
    have hIio : (Finset.univ.filter fun j => j < i) = Finset.Iio i := by
      ext j
      simp
    rw [hx0 W hW0]
    have hmk : Tendsto (fun k => markTime (y k).2 i) U (𝓝 W) := by
      have h : Continuous fun q : MarkedPoint m => markTime q.2 i := by
        unfold markTime
        fun_prop
      have h' := (h.tendsto w').comp hw'
      have e : markTime w'.2 i = W := by
        rw [hW, hIio]
        rfl
      rwa [e] at h'
    have hpt : Tendsto (fun k => (y k).1 i) U (𝓝 (w.2 i)) := by
      have h : Continuous fun q : MarkedPoint m => q.1 i := by fun_prop
      exact (h.tendsto w').comp hw'
    have h2 : Tendsto (fun k : ℕ => |W - markTime (y k).2 i| + 1/((k:ℝ)+1)) U (𝓝 0) := by
      have h := (hmk.const_sub W).abs.add hη
      simpa using h
    have h3 : dist (X W) (w.2 i) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' ((hX W).dist hpt) h2 fun k => ?_
      obtain ⟨r, hrpos, hrtime⟩ := HearingTetrahedra.Wave.ContactMesh.Samples.exists_retained_indices (hs k)
      have h4 := dist_lastNode_le (hpos k) (hcontact k) (hmesh k) hW0 (r i).val
      have h5 : nodePoint (z k) (r i).val = (y k).1 i := by
        unfold nodePoint
        rw [Fin.cast_val_eq_self]
        exact hrpos i
      have h6 : nodeTime (z k) (r i).val = markTime (y k).2 i := by
        rw [nodeTime_markTime, ← retainedTime_eq_markTime, ← retainedTime_eq_markTime]
        exact hrtime i
      rwa [h5, h6] at h4
    exact dist_le_zero.mp h3
  -- the affine turns at positive times
  have hlocal (t₀ : ℝ) (ht₀ : 1 ≤ t₀) : ∃ δ > 0,
      (∃ α β : ℝ, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ‖X t - X t₀‖^2 - t^2 = α + β * t) ∧
      ∀ e ∈ CompressedRays.tangent v (X t₀), ∃ α β : ℝ, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        ⟪e, X t⟫ = α + β * t := by
    obtain ⟨c, hc⟩ := exists_tetraCone_at (hXin t₀)
    have hρ := c.radius_pos
    set δ : ℝ := min (c.radius/16) (1/2) with hδdef
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδr : δ ≤ c.radius/16 := min_le_left _ _
    have hδh : δ ≤ 1/2 := min_le_right _ _
    set S : Set ℝ := Ioo (t₀ - δ) (t₀ + δ) with hS
    have hS0 (t : ℝ) (ht : t ∈ S) : 0 ≤ t := by linarith [ht.1]
    have hTime (t : ℝ) (ht : t ∈ S) :
        Tendsto (fun k => nodeTime (z k) (lastNode (hpos k) t)) U (𝓝 t) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun k => abs_nodeTime_lastNode_sub (hpos k) (hmesh k) (hS0 t ht)) hη
    have h1S : t₀ ∈ S := ⟨by linarith, by linarith⟩
    have h2S : t₀ + δ/2 ∈ S := ⟨by linarith, by linarith⟩
    have hne : t₀ ≠ t₀ + δ/2 := by linarith
    -- the window of nodes, on which all turns vanish
    have hbig : ∀ᶠ k : ℕ in U, 2 ≤ n k := by
      have h1 : ∀ᶠ k in (U : Filter ℕ), T/2 < ∑ i, (z k).2 i :=
        hTk.eventually_const_lt (by linarith)
      have h2 : ∀ᶠ k : ℕ in (U : Filter ℕ), 1/((k:ℝ)+1) < T/6 :=
        hη.eventually_lt_const (by positivity)
      filter_upwards [h1, h2] with k h1 h2
      by_contra h
      have h3 : ∑ i, (z k).2 i ≤ ∑ _i : Fin (n k+1), 1/((k:ℝ)+1) :=
        Finset.sum_le_sum fun i _ => hmesh k i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : ((n k+1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n k + 1 ≤ 2 by omega)
      have h5 : (0:ℝ) ≤ 1/((k:ℝ)+1) := by positivity
      have h6 := mul_le_mul_of_nonneg_right h4 h5
      linarith
    have hwin : ∀ᶠ k : ℕ in U, ∀ l,
        lastNode (hpos k) (t₀ - δ) ≤ l → l + 2 ≤ lastNode (hpos k) (t₀ + δ) →
        radialTurn c.origin (z k) (Nat.cast l : Fin (n k+1)) = 0 ∧
        ∀ e ∈ CompressedRays.tangent v (X t₀), axialTurn e (z k) (Nat.cast l : Fin (n k+1)) = 0 := by
      have h1 : ∀ᶠ k : ℕ in (U : Filter ℕ), 1/((k:ℝ)+1) < δ :=
        hη.eventually_lt_const hδ
      have h2 : ∀ᶠ k in (U : Filter ℕ),
          dist (nodePoint (z k) (lastNode (hpos k) t₀)) (X t₀) < δ :=
        (Metric.tendsto_nhds.mp (hX t₀)) δ hδ
      filter_upwards [h1, h2, hbig] with k hk1 hk2 hk3 l hlA hlB
      have hl1 : t₀ - δ - 1/((k:ℝ)+1) ≤ nodeTime (z k) (l+1) := by
        have h3 := abs_le.mp (abs_nodeTime_lastNode_sub (hpos k) (hmesh k)
          (show 0 ≤ t₀ - δ by linarith))
        have h4 := nodeTime_mono (hpos k)
          (show lastNode (hpos k) (t₀ - δ) ≤ l+1 by omega)
        linarith [h3.1]
      have hl2 : nodeTime (z k) (l+1) ≤ t₀ + δ :=
        (nodeTime_mono (hpos k) (show l+1 ≤ lastNode (hpos k) (t₀ + δ) by omega)).trans
          (nodeTime_lastNode_le (hpos k) (by linarith))
      have hnear : dist (nodePoint (z k) (l+1)) c.origin ≤ 4 * δ := by
        have h3 := dist_lastNode_le (hpos k) (hcontact k) (hmesh k)
          (show 0 ≤ t₀ by linarith) (l+1)
        have h4 : |t₀ - nodeTime (z k) (l+1)| ≤ δ + 1/((k:ℝ)+1) :=
          abs_le.mpr ⟨by linarith [show (0:ℝ) ≤ 1/((k:ℝ)+1) by positivity],
            by linarith [show (0:ℝ) ≤ 1/((k:ℝ)+1) by positivity]⟩
        have h5 := dist_triangle_left (nodePoint (z k) (l+1)) (X t₀)
          (nodePoint (z k) (lastNode (hpos k) t₀))
        rw [hc]
        linarith
      have hcast : (Nat.cast (l+1) : Fin (n k+1)) = (Nat.cast l : Fin (n k+1)) + 1 := Nat.cast_add_one l
      have hball := chart_ball hv c (q := (z k).1 ((Nat.cast l : Fin (n k+1))+1))
        (h := (z k).2 (Nat.cast l : Fin (n k+1)) + (z k).2 ((Nat.cast l : Fin (n k+1))+1)) (by
          rw [nodePoint, hcast] at hnear
          have h3 := hmesh k (Nat.cast l : Fin (n k+1))
          have h4 := hmesh k ((Nat.cast l : Fin (n k+1))+1)
          linarith)
      have hflat := hr k
      refine ⟨?_, fun e he => ?_⟩
      · by_contra h
        exact hflat ⟨hk3, l, c, hball, Or.inl h⟩
      · by_contra h
        rw [← hc] at he
        exact hflat ⟨hk3, l, c, hball, Or.inr ⟨e, he, h⟩⟩
    have hmemw (k : ℕ) (t : ℝ) (ht : t ∈ S) :
        lastNode (hpos k) (t₀ - δ) ≤ lastNode (hpos k) t ∧
          lastNode (hpos k) t ≤ lastNode (hpos k) (t₀ + δ) :=
      ⟨lastNode_mono (hpos k) ht.1.le, lastNode_mono (hpos k) ht.2.le⟩
    refine ⟨δ, hδ, ?_, fun e he => ?_⟩
    · refine affine_of_tendsto (f := (U : Filter ℕ))
        (H := fun k t => ‖nodePoint (z k) (lastNode (hpos k) t) - X t₀‖^2 -
          (nodeTime (z k) (lastNode (hpos k) t))^2)
        (T := fun k t => nodeTime (z k) (lastNode (hpos k) t))
        (fun t ht => ?_) hTime ?_ h1S h2S hne
      · exact (((hX t).sub_const _).norm.pow 2).sub ((hTime t ht).pow 2)
      · filter_upwards [hwin] with k hk
        set g : ℕ → ℝ := fun l => ‖nodePoint (z k) l - X t₀‖^2 - (nodeTime (z k) l)^2
          with hg
        have haff := affine_on_nodes (s := fun l => (z k).2 (Nat.cast l : Fin (n k+1)))
          (τ := nodeTime (z k)) (g := g) (fun l => hpos k _) (nodeTime_succ (z k))
          (A := lastNode (hpos k) (t₀ - δ)) (B := lastNode (hpos k) (t₀ + δ)) (by
            intro l hlA hlB
            have h := (hk l hlA hlB).1
            have hslope (i : ℕ) : (g (i+1) - g i) / (z k).2 (Nat.cast i : Fin (n k+1)) =
                (‖nodePoint (z k) (i+1) - X t₀‖^2 - ‖nodePoint (z k) i - X t₀‖^2) /
                  (z k).2 (Nat.cast i : Fin (n k+1)) -
                (2 * nodeTime (z k) i + (z k).2 (Nat.cast i : Fin (n k+1))) := by
              have h0 := (hpos k (Nat.cast i : Fin (n k+1))).ne'
              simp only [hg, nodeTime_succ]
              field_simp
              ring
            rw [hslope, hslope, nodeTime_succ]
            unfold radialTurn at h
            rw [hc] at h
            simp only [nodePoint, Nat.cast_add_one]
            linear_combination h)
        refine ⟨g (lastNode (hpos k) (t₀ - δ)) -
          (g (lastNode (hpos k) (t₀ - δ) + 1) - g (lastNode (hpos k) (t₀ - δ))) /
            (z k).2 (Nat.cast (lastNode (hpos k) (t₀ - δ)) : Fin (n k+1)) *
              nodeTime (z k) (lastNode (hpos k) (t₀ - δ)),
          (g (lastNode (hpos k) (t₀ - δ) + 1) - g (lastNode (hpos k) (t₀ - δ))) /
            (z k).2 (Nat.cast (lastNode (hpos k) (t₀ - δ)) : Fin (n k+1)), fun t ht => ?_⟩
        refine (haff _ (hmemw k t ht).1 (hmemw k t ht).2).trans ?_
        ring
    · refine affine_of_tendsto (f := (U : Filter ℕ))
        (H := fun k t => ⟪e, nodePoint (z k) (lastNode (hpos k) t)⟫)
        (T := fun k t => nodeTime (z k) (lastNode (hpos k) t))
        (fun t _ => ?_) hTime ?_ h1S h2S hne
      · exact Filter.Tendsto.inner tendsto_const_nhds (hX t)
      · filter_upwards [hwin] with k hk
        set g : ℕ → ℝ := fun l => ⟪e, nodePoint (z k) l⟫ with hg
        have haff := affine_on_nodes (s := fun l => (z k).2 (Nat.cast l : Fin (n k+1)))
          (τ := nodeTime (z k)) (g := g) (fun l => hpos k _) (nodeTime_succ (z k))
          (A := lastNode (hpos k) (t₀ - δ)) (B := lastNode (hpos k) (t₀ + δ)) (by
            intro l hlA hlB
            have h := (hk l hlA hlB).2 e he
            unfold axialTurn at h
            rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              inner_sub_right, inner_sub_right, sub_eq_zero, inv_mul_eq_div,
              inv_mul_eq_div] at h
            simp only [hg, nodePoint, Nat.cast_add_one]
            exact h)
        refine ⟨g (lastNode (hpos k) (t₀ - δ)) -
          (g (lastNode (hpos k) (t₀ - δ) + 1) - g (lastNode (hpos k) (t₀ - δ))) /
            (z k).2 (Nat.cast (lastNode (hpos k) (t₀ - δ)) : Fin (n k+1)) *
              nodeTime (z k) (lastNode (hpos k) (t₀ - δ)),
          (g (lastNode (hpos k) (t₀ - δ) + 1) - g (lastNode (hpos k) (t₀ - δ))) /
            (z k).2 (Nat.cast (lastNode (hpos k) (t₀ - δ)) : Fin (n k+1)), fun t ht => ?_⟩
        refine (haff _ (hmemw k t ht).1 (hmemw k t ht).2).trans ?_
        ring
  refine ⟨w, hwK, x, hLip, hxin, hper, ?_, hmarks⟩
  -- transfer to all times by periodicity
  intro t₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - t₀) / T)
  have hN1 : 1 ≤ t₀ + N * T := by
    have := (div_lt_iff₀ hT).mp hN
    linarith
  set P : ℝ := N * T with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨δ, hδ, ⟨α, β, hrad⟩, htan⟩ := hlocal (t₀ + P) hN1
  set δ' : ℝ := min δ (1/2) with hδ'
  have hmem (t : ℝ) (ht : |t - t₀| < δ') :
      t + P ∈ Ioo (t₀ + P - δ) (t₀ + P + δ) ∧ x t = X (t + P) := by
    have h1 := abs_lt.mp ht
    have h2 : δ' ≤ δ := min_le_left _ _
    have h3 : δ' ≤ 1/2 := min_le_right _ _
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hx t N ?_⟩
    rw [← hP]
    linarith [h1.1]
  have h0 : x t₀ = X (t₀ + P) := hx t₀ N (by rw [← hP]; linarith)
  refine ⟨δ', lt_min hδ (by norm_num), ?_, fun e he => ?_⟩
  · refine ⟨α + β * P + P^2, β + 2 * P, fun t ht => ?_⟩
    have h := hrad _ (hmem t ht).1
    rw [(hmem t ht).2, h0]
    linear_combination h
  · rw [h0] at he
    obtain ⟨a, b, hab⟩ := htan e he
    refine ⟨a + b * P, b, fun t ht => ?_⟩
    have h := hab _ (hmem t ht).1
    rw [(hmem t ht).2]
    linear_combination h

end HearingTetrahedra.Wave.ContactMesh

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox

/-- Away from periodic rays every fine contact sampling has a strict turn. -/
theorem localStrictReadings_strictTurn : LocalStrictReadings StrictTurn :=
  localStrictReadings_of_turnLimit HearingTetrahedra.Wave.ContactMesh.turnLimit

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
