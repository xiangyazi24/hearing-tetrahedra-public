import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.Reduction
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover

/-! # The trace estimate from separated pairs, contact cells and strict readings

Sampling every long gap near its middle makes all delays of the refined words
short. A refined tuple then has a mark off the closed tetrahedron, or two
adjacent positions farther apart than the delay between them, or it is a contact
tuple. The first case is proved here, the second is the named statement
`SeparatedBound`, and contact tuples are covered by two named statements about a
reading predicate. -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace BigOperators SchwartzMap ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox
open PeriodicTrace ForbiddenArc ImageEvaluation CutWord

/-- `z` arises from `y` by inserting samples into its gaps: retained positions
are kept and the delay of a split gap is the sum of the two new delays. -/
inductive Samples {m : ℕ} (y : MarkedPoint m) : ∀ n : ℕ, MarkedPoint n → Prop
  | refl : Samples y m y
  | step {n : ℕ} (z : MarkedPoint (n+1)) (i : Fin (n+1)) :
      Samples y n (dropMark i z) → Samples y (n+1) z

theorem Samples.trans {m n k : ℕ} {a : MarkedPoint m} {b : MarkedPoint n} {c : MarkedPoint k}
    (h : Samples a n b) (h' : Samples b k c) : Samples a k c := by
  induction h' with
  | refl => exact h
  | step z i _ ih => exact .step z i ih

/-- Positions in the closed tetrahedron and no pair of adjacent positions farther
apart than the delay between them. -/
def Contact (v : Fin 4 → Point) {n : ℕ} (z : MarkedPoint n) : Prop :=
  (∀ i, z.1 i ∈ closure (tetrahedronInterior v : Set Point)) ∧
    ∀ j, dist (z.1 (j+1)) (z.1 j) ≤ z.2 j

/-- A predicate on the refined tuples of a tetrahedron. -/
abbrev Reading := (Fin 4 → Point) → ∀ n : ℕ, MarkedPoint n → Prop

/-- At contact tuples with short delays where the reading holds, small buffers
admit the complementary estimate. -/
def ContactCellBound (R : Reading) : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (n N : ℕ) (z : MarkedPoint n),
      (∀ j, 0 < z.2 j ∧ z.2 j ≤ ρ) → Contact v z → R v n z →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord n → ℝ) (β : Buffers o), SmallBuffers β z δ →
        ∃ (t : Fin (n+1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β t (N+3) p C

/-- Away from periodic rays, the reading holds at every contact tuple of all
sufficiently fine samplings. -/
def LocalStrictReadings (R : Reading) : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → ∀ (m : ℕ) (K : Set (DelayPosition m)),
    IsCompact K → (∀ z ∈ K, ∀ i, 0 < z.1 i) → AwayFromPeriodicRays v K →
    ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ (y : MarkedPoint m), y ∈ swapSet K → ∀ (n : ℕ) (z : MarkedPoint n), Samples y n z →
        (∀ j, 0 < z.2 j ∧ z.2 j ≤ ρ) → Contact v z → R v n z

/-- The turn of the secant slopes of `‖x - a‖² - τ²` at the sample `j+1`. -/
def radialTurn {n : ℕ} (a : Point) (z : MarkedPoint n) (j : Fin (n+1)) : ℝ :=
  (‖z.1 (j+1+1) - a‖^2 - ‖z.1 (j+1) - a‖^2) / z.2 (j+1) -
    (‖z.1 (j+1) - a‖^2 - ‖z.1 j - a‖^2) / z.2 j - (z.2 j + z.2 (j+1))

/-- The turn of the secant slopes of `⟪e, x⟫` at the sample `j+1`. -/
def axialTurn {n : ℕ} (e : Point) (z : MarkedPoint n) (j : Fin (n+1)) : ℝ :=
  ⟪e, (z.2 (j+1))⁻¹ • (z.1 (j+1+1) - z.1 (j+1)) - (z.2 j)⁻¹ • (z.1 (j+1) - z.1 j)⟫

/-- A proposed reading: with at least three gaps, some adjacent pair of gaps, with a
cone chart valid as far as the two waves reach, has a nonzero radial or tangential
turn. With fewer gaps removing one of the pair would destroy it. -/
def StrictTurn : Reading := fun v n z =>
  2 ≤ n ∧ ∃ (j : Fin (n+1)) (c : TetraCone v),
    closure (tetrahedronInterior v : Set Point) ∩
        Metric.closedBall (z.1 (j+1)) (z.2 j + z.2 (j+1)) =
      closure (c.opens : Set Point) ∩ Metric.closedBall (z.1 (j+1)) (z.2 j + z.2 (j+1)) ∧
    (radialTurn c.origin z j ≠ 0 ∨
      ∃ e : Point, (∀ i ∈ faces v c.origin, ⟪grad v i, e⟫ = 0) ∧ axialTurn e z j ≠ 0)

/-- One smaller radius serves all points of a compact set. -/
theorem cellEstimate_of_pointwise {U : Opens Point} (B : DirichletEigenbasis U) (N : ℕ) {n : ℕ}
    {S : Set (MarkedPoint n)} (hS : IsCompact S)
    (H : ∀ z ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord n → ℝ) (β : Buffers o),
      SmallBuffers β z δ →
        ∃ (t : Fin (n+1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β t (N+3) p C) :
    CellEstimate B N S := by
  classical
  choose δ hδ h using H
  let V : ∀ z ∈ S, Set (MarkedPoint n) := fun z hz =>
    ⋂ q, {y | |coord y q - coord z q| < δ z hz / 2}
  have hVo (z) (hz : z ∈ S) : IsOpen (V z hz) :=
    isOpen_iInter_of_finite fun q =>
      isOpen_lt ((continuous_coord q).sub continuous_const).abs continuous_const
  have hVz (z) (hz : z ∈ S) : z ∈ V z hz := mem_iInter.mpr fun q => by
    change |coord z q - coord z q| < δ z hz / 2
    rw [sub_self, abs_zero]
    exact half_pos (hδ z hz)
  obtain ⟨F, hcov⟩ := hS.elim_finite_subcover (fun z : S => V z.1 z.2) (fun z => hVo _ _)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hVz z hz⟩)
  have hmin : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ F, d ≤ δ z.1 z.2 / 2 := by
    rcases F.eq_empty_or_nonempty with hF | hF
    · exact ⟨1, one_pos, by simp [hF]⟩
    obtain ⟨z, _, hz⟩ := F.exists_min_image (fun z => δ z.1 z.2 / 2) hF
    exact ⟨_, half_pos (hδ z.1 z.2), hz⟩
  obtain ⟨d, hd, hdle⟩ := hmin
  refine ⟨d, hd, fun y hy o β hβ => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hcov hy)
  obtain ⟨hzF, hyV⟩ := mem_iUnion.mp hz
  refine h z.1 z.2 o β (fun q x hx => ?_)
  have h1 := hβ q hx
  have h2 := abs_lt.mp (show |coord y q - coord z.1 q| < δ z.1 z.2 / 2 from mem_iInter.mp hyV q)
  have h3 := hdle z hzF
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Sampling the long gaps near their middles. -/
theorem exists_fine_refinement {U : Set Point} {f : ℕ → Point → ℂ} (hf : OrthonormalModes f)
    (hcar : CarriedBy f U) {freq : ℕ → ℝ} (hg : CubicGrowth freq) {p : Point} (hp : p ∈ U)
    (hU : Bornology.IsBounded U) {ρ : ℝ} (hρ : 0 < ρ) (W : ℕ) :
    ∀ (m : ℕ) (S : Set (MarkedPoint m)), IsCompact S → (∀ z ∈ S, ∀ i, 0 < z.2 i) →
      ∀ e : Fin (m+1) → ℕ, (∑ i, (2^(e i) - 1)) = W →
      (∀ z ∈ S, ∀ i, z.2 i ≤ ρ * (1 + 3 * 2^(e i)) / 4) →
      ∃ R : Refinement f freq S, ∀ g, ∀ z ∈ tsupport (R.weight g), R.map g z ∈ S →
        Samples (R.map g z) (R.depth g) z ∧ ∀ j, 0 < z.2 j ∧ z.2 j ≤ ρ := by
  classical
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro m S hS hpos e hW hle
    by_cases h0 : ∀ i, e i = 0
    · refine ⟨Refinement.one f freq hS, fun g z _ hz => ⟨.refl, fun j => ⟨hpos z hz j, ?_⟩⟩⟩
      have h := hle z hz j
      rw [h0 j] at h
      norm_num at h
      linarith
    obtain ⟨i, hi⟩ := not_forall.mp h0
    have hmin : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S, d ≤ z.2 i := by
      rcases S.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn h
        ((continuous_apply i).comp continuous_snd).continuousOn
      exact ⟨a.2 i, hpos a ha i, fun z hz => hmin hz⟩
    obtain ⟨d, hd, hdle⟩ := hmin
    let η : ℝ := min ρ d / 8
    have hη : 0 < η := div_pos (lt_min hρ hd) (by norm_num)
    have hηρ : η ≤ ρ / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hηd : η ≤ d / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    obtain ⟨ψ, hψ, ⟨I, hI, hψI⟩, hψ1, hψs⟩ :=
      exists_split_law (hS.image ((continuous_apply i).comp continuous_snd)) hη
    obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff hU.isCompact_closure
    let R : Refinement f freq S := Refinement.sample hf hcar hg i hS hp
      (fun _ : Unit => χ) (fun _ => hχ) (fun _ => hχc)
      (fun x hx => by simpa using hχ1 x (subset_closure hx)) ψ hψ hI hψI
      (fun z hz => hψ1 _ ⟨z, hz, rfl⟩)
    let S' : Set (MarkedPoint (m+1)) := tsupport (R.weight ()) ∩ (R.map ()) ⁻¹' S
    have hS' : IsCompact S' :=
      (R.test ()).2.isCompact.inter_right (hS.isClosed.preimage (R.map ()).continuous)
    have hsplit (z : MarkedPoint (m+1)) (hz : z ∈ tsupport (R.weight ())) :
        |z.2 i.succ - (dropMark i z).2 i / 2| ≤ η := by
      have hcl : IsClosed {z : MarkedPoint (m+1) | |z.2 i.succ - (dropMark i z).2 i / 2| ≤ η} :=
        isClosed_le ((((continuous_apply i.succ).comp continuous_snd).sub
          (((continuous_apply i).comp
            (contDiff_dropMark i).continuous.snd).div_const 2)).abs) continuous_const
      refine closure_minimal (fun y hy => ?_) hcl hz
      exact hψs _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have hfirst (z : MarkedPoint (m+1)) :
        z.2 (i.succ.succAbove i) = (dropMark i z).2 i - z.2 i.succ := by
      change _ = joinDelay i z.2 i - z.2 i.succ
      simp [joinDelay, Fin.removeNth]
    have hother (z : MarkedPoint (m+1)) (l : Fin (m+1)) (hl : l ≠ i) :
        z.2 (i.succ.succAbove l) = (dropMark i z).2 l := by
      change _ = joinDelay i z.2 l
      simp [joinDelay, Fin.removeNth, Pi.single_eq_of_ne hl]
    let e' : Fin (m+2) → ℕ :=
      i.succ.insertNth (e i - 1) (Function.update e i (e i - 1))
    have he'1 : e' i.succ = e i - 1 := Fin.insertNth_apply_same (α := fun _ => ℕ) _ _ _
    have he'2 (l : Fin (m+1)) : e' (i.succ.succAbove l) = Function.update e i (e i - 1) l :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℕ) _ _ _ _
    have hpow : 2^(e i) = 2 * 2^(e i - 1) := by
      conv_lhs => rw [show e i = (e i - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have h1le : 1 ≤ 2^(e i - 1) := Nat.one_le_two_pow
    have hW' : (∑ l, (2^(e' l) - 1)) + 1 = W := by
      rw [Fin.sum_univ_succAbove _ i.succ, he'1]
      simp only [he'2]
      rw [← hW, ← Finset.add_sum_erase _ (fun l => 2^(e l) - 1) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun l => 2^(Function.update e i (e i - 1) l) - 1)
          (Finset.mem_univ i), Function.update_self]
      have h : (∑ l ∈ Finset.univ.erase i, (2^(Function.update e i (e i - 1) l) - 1)) =
          ∑ l ∈ Finset.univ.erase i, (2^(e l) - 1) :=
        Finset.sum_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [h, hpow]
      omega
    have hhalf (z : MarkedPoint (m+1)) (hz : z ∈ S') :
        (0 < z.2 i.succ ∧ z.2 i.succ ≤ ρ * (1 + 3 * 2^(e i - 1)) / 4) ∧
          (0 < z.2 (i.succ.succAbove i) ∧
            z.2 (i.succ.succAbove i) ≤ ρ * (1 + 3 * 2^(e i - 1)) / 4) := by
      have hzS : dropMark i z ∈ S := hz.2
      have h1 := abs_le.mp (hsplit z hz.1)
      have h2 := hdle _ hzS
      have h3 := hle _ hzS i
      have h4 : (2:ℝ)^(e i) = 2 * 2^(e i - 1) := by exact_mod_cast hpow
      rw [h4] at h3
      rw [hfirst]
      refine ⟨⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩,
        ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩⟩
    have hpos' (z : MarkedPoint (m+1)) (hz : z ∈ S') (j : Fin (m+2)) : 0 < z.2 j := by
      rcases eq_or_ne j i.succ with rfl | hj
      · exact (hhalf z hz).1.1
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      rcases eq_or_ne l i with rfl | hl
      · exact (hhalf z hz).2.1
      rw [hother z l hl]
      exact hpos _ hz.2 l
    have hle' (z : MarkedPoint (m+1)) (hz : z ∈ S') (j : Fin (m+2)) :
        z.2 j ≤ ρ * (1 + 3 * 2^(e' j)) / 4 := by
      rcases eq_or_ne j i.succ with rfl | hj
      · rw [he'1]
        exact (hhalf z hz).1.2
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [he'2]
      rcases eq_or_ne l i with rfl | hl
      · rw [Function.update_self]
        exact (hhalf z hz).2.2
      rw [hother z l hl, Function.update_of_ne hl]
      exact hle _ hz.2 l
    obtain ⟨R', hR'⟩ := ih (∑ l, (2^(e' l) - 1)) (by omega) (m+1) S' hS' hpos' e' rfl hle'
    refine ⟨{ G := R'.G
              fin := R'.fin
              depth := R'.depth
              map := fun g => (R.map ()).comp (R'.map g)
              weight := fun g z => R'.weight g z * R.weight () (R'.map g z)
              test := fun g => jointTest_weight_comp (R'.test g) _ (R.test ())
              identity := fun u hu hsub k => ?_ }, fun g z hz hzS => ?_⟩
    · have h1 := R.identity u hu hsub k
      have h2 : (∑ g ∈ @Finset.univ R.G R.fin, cyclicTrace f freq
            (fun z => R.weight g z * u (R.map g z)) k) =
          cyclicTrace f freq (fun z => R.weight () z * u (R.map () z)) k := by
        change (∑ g ∈ @Finset.univ Unit _, cyclicTrace f freq
          (fun z => R.weight () z * u (R.map () z)) k) = _
        rw [Finset.univ_unique, Finset.sum_singleton]
      have h3 : tsupport (fun z => R.weight () z * u (R.map () z)) ⊆ S' := fun z hz =>
        ⟨tsupport_mul_subset_left hz,
          hsub (tsupport_comp_subset_preimage u (R.map ()).continuous
            (tsupport_mul_subset_right hz))⟩
      refine h1.trans (h2.trans ((R'.identity _ (jointTest_weight_comp (R.test ()) _ hu) h3 k).trans
        ?_))
      refine Finset.sum_congr rfl (fun g _ => ?_)
      congr 1
      funext z
      exact (mul_assoc _ _ _).symm
    · have hz1 : z ∈ tsupport (R'.weight g) := tsupport_mul_subset_left hz
      have hz2 : R'.map g z ∈ tsupport (R.weight ()) :=
        tsupport_comp_subset_preimage (R.weight ()) (R'.map g).continuous
          (tsupport_mul_subset_right hz)
      have hz3 : R'.map g z ∈ S' := ⟨hz2, hzS⟩
      obtain ⟨hs, hb⟩ := hR' g z hz1 hz3
      refine ⟨Samples.trans ?_ hs, hb⟩
      exact Samples.step (R'.map g z) i .refl

/-- A mark off the closed tetrahedron kills the complementary word. -/
private theorem outside_bound {U : Opens Point} (B : DirichletEigenbasis U) {n : ℕ}
    (z : MarkedPoint n) (i : Fin (n+1)) (hi : z.1 i ∉ closure (U : Set Point)) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord n → ℝ) (β : Buffers o), SmallBuffers β z δ →
      ∃ (t : Fin (n+1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β t (N+3) p C := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ hi
  refine ⟨r/4, by positivity, fun o β hβ => ⟨i, 0, 0, le_rfl, fun k _ a => ?_⟩⟩
  have hsite (x : Point) (hx : x ∈ U) :
      site (m := n) 0 jointTest_zero o β a i x = 0 := by
    by_contra h
    have hd (d : Fin 3) : |x d - z.1 i d| < r/4 := by
      have h0 : β.val (Sum.inl (i,d)) (x d) ≠ 0 := fun h0 => h
        (Finset.prod_eq_zero (Finset.mem_univ d) (by simp [factor, h0]))
      have h1 := hβ (Sum.inl (i,d)) (subset_tsupport _ h0)
      change x d ∈ Ioo (z.1 i d - r/4) (z.1 i d + r/4) at h1
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    have hxz : dist x (z.1 i) < r := by
      have h2 : ‖x - z.1 i‖ ≤ 3 * (r/4) := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
        have h3 (d : Fin 3) : ‖(x - z.1 i) d‖^2 ≤ (r/4)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by
            rw [Real.norm_eq_abs]
            exact (hd d).le) 2
        refine (Finset.sum_le_sum fun d _ => h3 d).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg r]
      rw [dist_eq_norm]
      linarith
    exact hball hxz (subset_closure hx)
  have hmark : markOp (U := U) 0 jointTest_zero o β a i = 0 := by
    have hc := contDiff_site (m := n) 0 jointTest_zero o β a i
    have hspec := (physicalScalarFactor_spec U _ hc 1 zero_le_one
      (norm_site_le (m := n) 0 jointTest_zero o β a i)).1
    refine ContinuousLinearMap.ext fun g => ?_
    have h : ⇑(markOp (U := U) 0 jointTest_zero o β a i) = fun _ => 0 := by
      refine DenseRange.equalizer (dense_toClosedRange _)
        (markOp (U := U) 0 jointTest_zero o β a i).continuous continuous_const (funext fun φ => ?_)
      change physicalScalarFactor U _ (testValue U φ) = 0
      rw [hspec]
      have h0 : smoothScalarTests U (site (m := n) 0 jointTest_zero o β a i) φ = 0 := by
        refine DFunLike.ext _ _ fun x => ?_
        rw [smoothScalarTests_apply U hc]
        change _ = (0:ℂ)
        by_cases hx : x ∈ U
        · rw [hsite x hx, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (φ.tsupport_subset h)),
            mul_zero]
      rw [h0, map_zero]
    exact congrFun h g
  have h : complement (stepOp B 0 jointTest_zero o β a k)
      (markOp (U := U) 0 jointTest_zero o β a i) i = 0 := by
    rw [hmark]
    exact ContinuousLinearMap.zero_comp _
  rw [h, ContinuousLinearMap.opNorm_zero, zero_mul, zero_mul]

/-- Two adjacent positions farther apart than the delay between them give the
complementary estimate at all small buffers. -/
def SeparatedBound : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (n N : ℕ) (z : MarkedPoint n)
      (j : Fin (n+1)), 0 ≤ z.2 j → z.2 j < dist (z.1 (j+1)) (z.1 j) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord n → ℝ) (β : Buffers o), SmallBuffers β z δ →
        ∃ (t : Fin (n+1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β t (N+3) p C

/-- Contact cells and strict readings give the refined cell estimate. -/
theorem refinedCellEstimate_of_reading {R : Reading} (hsep : SeparatedBound)
    (hc : ContactCellBound R) (hd : LocalStrictReadings R) : RefinedCellEstimate := by
  intro v hv B m K hK hpos haway N
  have hU := isBounded_tetrahedronInterior v
  obtain ⟨p, hp⟩ := interior_nonempty hv
  obtain ⟨ρ₀, hρ₀, hc⟩ := hc v hv
  obtain ⟨ρ, hρ, hρle, hd⟩ := hd v hv m K hK hpos haway ρ₀ hρ₀
  have hS := isCompact_swapSet hK
  have hSpos (z : MarkedPoint m) (hz : z ∈ swapSet K) (i : Fin (m+1)) : 0 < z.2 i :=
    hpos _ hz i
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (f := fun z : MarkedPoint m => z.2)
    continuous_snd.continuousOn
  obtain ⟨e₀, he⟩ := pow_unbounded_of_one_lt (4 * D / (3 * ρ)) (one_lt_two (α := ℝ))
  have hlong (z : MarkedPoint m) (hz : z ∈ swapSet K) (i : Fin (m+1)) :
      z.2 i ≤ ρ * (1 + 3 * 2^e₀) / 4 := by
    have h1 : z.2 i ≤ D := (le_abs_self _).trans ((norm_le_pi_norm z.2 i).trans (hD z hz))
    have h2 := (div_lt_iff₀ (show 0 < 3 * ρ by positivity)).mp he
    linarith
  have hcar : CarriedBy (eigenModes B) (tetrahedronInterior v) := fun _ => physical_ae_zero _
  obtain ⟨Rf, hR⟩ := exists_fine_refinement (orthonormal_eigenModes B) hcar
    (cubicGrowth_eigenFrequency B) hp hU hρ _ m (swapSet K) hS hSpos (fun _ => e₀) rfl hlong
  refine ⟨Rf, fun g => ?_⟩
  refine cellEstimate_of_pointwise B N
    ((Rf.test g).2.isCompact.inter_right (hS.isClosed.preimage (Rf.map g).continuous))
    (fun z hz => ?_)
  obtain ⟨hs, hb⟩ := hR g z hz.1 hz.2
  by_cases hin : ∀ i, z.1 i ∈ closure (tetrahedronInterior v : Set Point)
  swap
  · obtain ⟨i, hi⟩ := not_forall.mp hin
    exact outside_bound B z i hi N
  by_cases hch : ∀ j, dist (z.1 (j+1)) (z.1 j) ≤ z.2 j
  swap
  · obtain ⟨j, hj⟩ := not_forall.mp hch
    exact hsep v hv B _ N z j (hb j).1.le (not_le.mp hj)
  exact hc B _ N z (fun j => ⟨(hb j).1, (hb j).2.trans hρle⟩) ⟨hin, hch⟩
    (hd _ hz.2 _ z hs hb ⟨hin, hch⟩)

theorem periodicTraceEstimate_of_reading {R : Reading} (hsep : SeparatedBound)
    (hc : ContactCellBound R) (hd : LocalStrictReadings R) (cut : ∀ m : ℕ, Fin (m+1)) : PeriodicTraceEstimate cut :=
  periodicTraceEstimate_of_refinedCellEstimate (refinedCellEstimate_of_reading hsep hc hd) cut

/-- The forbidden trace statement from the two named inputs. -/
theorem forbiddenTrace_of_reading {R : Reading} (hsep : SeparatedBound)
    (hc : ContactCellBound R) (hd : LocalStrictReadings R) : ForbiddenTrace :=
  forbiddenTrace_of_estimate (periodicTraceEstimate_of_reading hsep hc hd fun _ => 0)

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
