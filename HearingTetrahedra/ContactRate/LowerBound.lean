import HearingTetrahedra.ContactRate.Schedule
import HearingTetrahedra.ContactRate.UpperBound
import HearingTetrahedra.ContactRate.Scale
import HearingTetrahedra.ContactRate.GridEnergy
import HearingTetrahedra.ContactRate.PhysicalLanes

/-! # Lower contact rate on the selected physical row -/
noncomputable section
namespace HearingTetrahedra.ContactRate
open TetraGram CumulativeOrders ContactTypes GridGaussian WithLp
open scoped BigOperators

/-- Rotate a known row so its chosen positive-weight point is the wrap pivot. -/
def pivotRot (a : Face) : Equiv.Perm Face := Equiv.addLeft a

@[simp] theorem pivotRot_zero (a : Face) : pivotRot a 0 = a := by simp [pivotRot]

/-- Rank-to-label maps for the three canonical rows. -/
def canonicalFaces (k : Fin 3) : Equiv.Perm Face :=
  (![Equiv.swap 2 3, Equiv.refl _, Equiv.swap 1 2] : Fin 3 → Equiv.Perm Face) k

@[simp] theorem canonicalFaces_apply (k : Fin 3) (i : Face) : canonicalFaces k i = GridEnergy.faceAt k i := by
  fin_cases k <;> fin_cases i <;> decide

/-- Chronological rank to physical label after cutting at the selected vertex. -/
def pivotOrder (k : Fin 3) (a : Face) : Equiv.Perm Face := (pivotRot a).trans (canonicalFaces k)

/-- Cyclic rotation leaves the list of successive differences unchanged up to
the same rotation, including the closing fourth difference. -/
theorem rotate_weights (p : Face → Point) (a i : Face) (r : Fin 3) :
    GridEnergy.weights (p ∘ pivotRot a) i r = GridEnergy.weights p (pivotRot a i) r := by
  fin_cases a <;> fin_cases i <;> rfl

/-- On the rotated selected row the physical score has precisely the
successive increments of its normalized cumulative points. -/
theorem labeled_weights (v : Face → Point) (k : Fin 3) (a i : Face) (r : Fin 3) :
    normalCoordinate v (pivotOrder k a i) r =
      GridEnergy.weights (normalizedPoints v k ∘ pivotRot a) i r := by
  rw [rotate_weights,← GridEnergy.physicalWeight_eq]
  change normalCoordinate v (canonicalFaces k (pivotRot a i)) r = _
  rw [canonicalFaces_apply]
  simp only [normalCoordinate,GridEnergy.physicalWeight,steps,PiLp.smul_apply,smul_eq_mul]
  change _ / (3 * volume v) = (3 * volume v)⁻¹ * _
  ring

/-- Finite Gaussian coefficients are unchanged by simultaneous permutation of
labels and their times. -/
theorem step_reindex {N : ℕ} (w : Face → Fin 3 → ℝ) (t : Face → Fin N)
    (π : Equiv.Perm Face) :
    (step w (fun i => (t i).val) : Fin N × Fin 3 → ℝ) =
      step (w ∘ π) (fun i => (t (π i)).val) := by
  funext j
  exact (Equiv.sum_comp π (fun i => if j.1.val < (t i).val then w i j.2 else 0)).symm

/-- The box wrap occupation and the three nonwrapping differences are exactly
its integer gap tuple, with the count at vertex zero split between both ends. -/
theorem ChartBox.grid_duration {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) (π : Equiv.Perm Face) (hπ : B.posOf = π.symm) :
    GridEnergy.duration (B.time x ∘ π) = fun i => (B.durations x i:ℝ) := by
  let s := B.time x ∘ π
  have hs (i : Face) : (s i).val = stamps x.1.val (B.gaps x) i := by
    simp [s,ChartBox.time,hπ]
  have hm : Monotone s := by
    intro i j h
    change (s i).val ≤ (s j).val
    rw [hs,hs]; exact stamps_mono _ _ h
  change GridEnergy.duration s = _
  rw [GridEnergy.duration_values s hm]
  have room := B.before_tail x 3
  rw [stamps_last] at room
  have room' : (∑ i, B.gaps x i) ≤ N := by omega
  let g := B.gaps x
  let o : ℕ := x.1.val
  have wrap : (B.durations x 0:ℝ) = N - (g 0 + g 1 + g 2) := by
    change ((N - ∑ i, B.gaps x i : ℕ):ℝ) = _
    rw [Nat.cast_sub room',Nat.cast_sum,Fin.sum_univ_three]
  funext i
  fin_cases i
  · change (N:ℝ) + ((s 0).val:ℝ) - ((s 3).val:ℝ) = (B.durations x 0:ℝ)
    rw [wrap,hs,hs]
    change (N:ℝ) + (o:ℝ) - ((o + g 0 + g 1 + g 2 : ℕ):ℝ) = _
    push_cast
    ring
  · change ((s 1).val:ℝ) - ((s 0).val:ℝ) = (g 0:ℝ)
    rw [hs,hs]
    change ((o + g 0 : ℕ):ℝ) - (o:ℝ) = _
    push_cast
    ring
  · change ((s 2).val:ℝ) - ((s 1).val:ℝ) = (g 1:ℝ)
    rw [hs,hs]
    change ((o + g 0 + g 1 : ℕ):ℝ) - ((o + g 0 : ℕ):ℝ) = _
    push_cast
    ring
  · change ((s 3).val:ℝ) - ((s 2).val:ℝ) = (g 2:ℝ)
    rw [hs,hs]
    change ((o + g 0 + g 1 + g 2 : ℕ):ℝ) - ((o + g 0 + g 1 : ℕ):ℝ) = _
    push_cast
    ring

/-- The lower bound for an order of the faces. -/
theorem ChartBox.physical_energy {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (v : Face → Point) (k : Fin 3) (a : Face) (x : B.Index) (hN : 0 < N)
    (hp : B.posOf = (pivotOrder k a).symm) :
    energy (gridCoeff (normalCoordinate v) (B.time x)) =
      gapExponent (normalizedPoints v k ∘ pivotRot a) (fun i => (B.durations x i:ℝ)) (N:ℝ) := by
  let π := pivotOrder k a
  let s := B.time x ∘ π
  have hs : Monotone s := by
    intro i j hij
    change stamps x.1.val (B.gaps x) (B.posOf (π i)) ≤ stamps x.1.val (B.gaps x) (B.posOf (π j))
    rw [hp]; simpa [π] using (stamps_mono x.1.val (B.gaps x) hij)
  have hw : normalCoordinate v ∘ π = GridEnergy.weights (normalizedPoints v k ∘ pivotRot a) :=
    funext (fun i => funext (labeled_weights v k a i))
  unfold gridCoeff
  rw [step_reindex (N:=N) (normalCoordinate v) (B.time x) π,hw]
  change energy (center (step (GridEnergy.weights _) (fun i => (s i).val) : Fin N × Fin 3 → ℝ)) = _
  rw [GridEnergy.energy_eq hN _ s hs,B.grid_duration x π hp]

/-- All nonpivot sphere contacts in the chosen unwrapped order, not just the
positive weights of the optimal certificate. -/
def activeLanes (v : Face → Point) (k : Fin 3) (a : Face) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun j => pivotRot a j.succ ∈ rowContacts v k

@[simp] theorem mem_activeLanes (v : Face → Point) (k : Fin 3) (a : Face) (j : Fin 3) :
    j ∈ activeLanes v k a ↔ pivotRot a j.succ ∈ rowContacts v k := by classical simp [activeLanes]

/-- The new free indices enumerate precisely the old contacts other than a. -/
theorem activeLanes_image (v : Face → Point) (k : Fin 3) (a : Face) :
    (activeLanes v k a).image (fun j : Fin 3 => pivotRot a j.succ) = (rowContacts v k).erase a := by
  classical
  ext i
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_erase.mpr
    refine ⟨?_,(mem_activeLanes v k a j).1 hj⟩
    intro he
    have hh := (pivotRot a).injective (he.trans (pivotRot_zero a).symm)
    exact Fin.succ_ne_zero j hh
  · intro hi
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
    have hn : (pivotRot a).symm i ≠ 0 := by
      intro he
      have hh := congrArg (pivotRot a) he
      apply hne; simpa only [Equiv.apply_symm_apply,pivotRot_zero] using hh
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hn
    have he : pivotRot a j.succ = i := by rw [hj,Equiv.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨j,(mem_activeLanes v k a j).2 (by rw [he]; exact hm),he⟩

theorem activeLanes_card (v : Face → Point) (k : Fin 3) (a : Face) (ha : a ∈ rowContacts v k) :
    (activeLanes v k a).card = (rowContacts v k).card-1 := by
  classical
  have hi : Function.Injective (fun j : Fin 3 => pivotRot a j.succ) :=
    (pivotRot a).injective.comp (Fin.succ_injective 3)
  rw [← Finset.card_image_of_injective _ hi, activeLanes_image, Finset.card_erase_of_mem ha]

/-- Every nonspherical (hence omitted) coordinate has zero certificate weight. -/
theorem omittedLane_weight (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3)
    (a : Face) {j : Fin 3} (hj : j ∉ activeLanes v k a) : (certificate v k).weight (pivotRot a j.succ) = 0 := by
  have notpos : ¬ 0 < (certificate v k).weight (pivotRot a j.succ) := by
    intro hp
    apply hj
    exact (mem_activeLanes v k a j).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (radialSlack_eq_zero_iff v hv k _).2 ((certificate v k).touches _ hp)⟩)
  exact le_antisymm (le_of_not_gt notpos) ((certificate v k).simplex.1 _)

/-- Free contact mass is exactly one minus the selected pivot mass. -/
theorem activeMass_eq (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) (a : Face) :
    (∑ j : ↥(activeLanes v k a), (certificate v k).weight (pivotRot a j.val.succ)) =
      1-(certificate v k).weight a := by
  classical
  let f (j : Fin 3) := (certificate v k).weight (pivotRot a j.succ)
  have hs := Equiv.sum_comp (pivotRot a) (certificate v k).weight
  rw [(certificate v k).simplex.2,Fin.sum_univ_succ,pivotRot_zero] at hs
  have hf : (∑ j ∈ activeLanes v k a, f j) = ∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => omittedLane_weight v hv k a hj)
  change (∑ j : ↥(activeLanes v k a), f j) = _
  rw [← Finset.sum_subtype (activeLanes v k a) (fun _ => Iff.rfl) f]
  change (∑ j ∈ activeLanes v k a, f j) = _
  rw [hf]
  change (∑ j : Fin 3, (certificate v k).weight (pivotRot a j.succ)) = _
  linarith

/-- Positive pivot and positive off-pivot mass leave a fixed interior fraction
for origins and for a common terminal stretch. -/
theorem choose_cut_fraction (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    ∃ (a : Face) (δ : ℝ), 0 < (certificate v k).weight a ∧ 0 < δ ∧
      (1-(certificate v k).weight a)+3*δ ≤ 1 ∧
      2*δ ≤ 1-(certificate v k).weight a := by
  classical
  obtain ⟨a,ha,hm⟩ := pivot_and_free_mass v hv k
  have eq := Finset.sum_erase_add Finset.univ (certificate v k).weight (Finset.mem_univ a)
  rw [(certificate v k).simplex.2] at eq
  have rest : 0 < 1-(certificate v k).weight a := by linarith
  let d := min ((certificate v k).weight a) (1-(certificate v k).weight a)
  refine ⟨a,d/4,ha,div_pos (lt_min ha rest) (by norm_num),?_,?_⟩
  · have := min_le_left ((certificate v k).weight a) (1-(certificate v k).weight a)
    dsimp [d]; linarith
  · have := min_le_right ((certificate v k).weight a) (1-(certificate v k).weight a)
    dsimp [d]; linarith

/-- The guards used by roundedChart all hold at every integer beyond one
explicit square threshold. The threshold depends only on the fixed row. -/
theorem large_mesh_guards (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N ∧ 2 ≤ δ*(N:ℝ) ∧
      (k:ℝ) ≤ δ*(N:ℝ) ∧ 2*(k:ℝ)*Real.sqrt (N:ℝ) ≤ δ*(N:ℝ) ∧ 2 ≤ Real.sqrt (N:ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (2:ℝ) ((2+2*(k:ℝ))/δ))
  refine ⟨b^2,?_⟩
  intro N hN
  have ns : (b:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast hN
  have bs := Real.le_sqrt_of_sq_le ns
  have sr : 2 ≤ Real.sqrt (N:ℝ) := ((le_max_left _ _).trans hb.le).trans bs
  have ds : 2+2*(k:ℝ) ≤ δ*Real.sqrt (N:ℝ) := by
    have h := ((div_le_iff₀ hd).mp (((le_max_right _ _).trans hb.le).trans bs))
    linarith
  have sq := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have sn : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by nlinarith [mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (show 0 ≤ Real.sqrt (N:ℝ)-1 by linarith)]
  have dn := mul_le_mul_of_nonneg_left sn hd.le
  have kn : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have dg : 2*(k:ℝ) ≤ δ*Real.sqrt (N:ℝ) := by linarith
  have hcoef := mul_le_mul_of_nonneg_right dg (Real.sqrt_nonneg (N:ℝ))
  have sq' := congrArg (fun y:ℝ => δ*y) sq
  have hh : (0:ℝ) < N := by linarith
  exact ⟨by exact_mod_cast hh,
    by linarith,by linarith,by nlinarith only [hcoef,sq'],sr⟩

/-- Both the center and its labelled radial slacks are preserved by the
specific positive-pivot reindexing (without an orientation assumption). -/
theorem pivotMean (v : Face → Point) (k : Fin 3) (a : Face) :
    HearingTetrahedra.ContactTypes.mean (normalizedPoints v k ∘ pivotRot a) ((certificate v k).weight ∘ pivotRot a) =
      HearingTetrahedra.ContactTypes.mean (normalizedPoints v k) (certificate v k).weight := by
  exact Equiv.sum_comp (pivotRot a) (fun i => (certificate v k).weight i • normalizedPoints v k i)

theorem pivotSlack (v : Face → Point) (k : Fin 3) (a i : Face) :
    normalizedRadius v k^2 - ‖(normalizedPoints v k ∘ pivotRot a) i -
      HearingTetrahedra.ContactTypes.mean (normalizedPoints v k ∘ pivotRot a) ((certificate v k).weight ∘ pivotRot a)‖^2 =
      radialSlack v k (pivotRot a i) := by rw [pivotMean]; rfl

open MeasureTheory in
/-- Any one of the sampled schedules has positive expected exponential, already
giving positivity at all initial mesh sizes. -/
theorem gridMoment_pos (w : Face → Fin 3 → ℝ) {N : ℕ} (hN : 0 < N) : 0 < gridMoment N w := by
  classical
  let t : Face → Fin N := fun _ => ⟨0,hN⟩
  have h := integral_mono (tilt_integrable (gridCoeff w t)) (peak_integrable (gridCoeff (N:=N) w) Finset.univ)
    (fun x => tilt_le_peak (gridCoeff w) Finset.univ (Finset.mem_univ t) x)
  rw [tilt_moment] at h
  exact (Real.exp_pos _).trans_le h

/-- Separate the fixed factor in the diagonal moment estimate. -/
theorem lower_ratio_scale (n δ b z K U H : ℝ) (m : ℕ) (hK : 0 < K)
    (card : ((δ/2)*n)*(Real.sqrt n/2)^m ≤ U*H^m) :
    ((δ/2)*(1/2:ℝ)^m*Real.exp (-2*b)/K^4)*
      (n*(Real.exp z*(Real.sqrt n)^m)) ≤ U*H^m * (Real.exp (z-b))^2 / (Real.exp z*K^4) := by
  calc
    _ = (((δ/2)*n)*(Real.sqrt n/2)^m) * (Real.exp z*Real.exp (-2*b)/K^4) := by
      rw [show Real.sqrt n/2 = Real.sqrt n*(1/2:ℝ) by ring, mul_pow]
      ring
    _ ≤ (U*H^m)*(Real.exp z*Real.exp (-2*b)/K^4) :=
      mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by rw [←diagonal_ratio z b]; field_simp [hK.ne',Real.exp_ne_zero]

/-- Every physical row supplies its contact-count lower scale for the finite Gaussian maximum, uniformly over positive integer mesh lengths. -/
theorem physical_row_grid_lower (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      c*((N:ℝ)*rowScale v k N) ≤ gridMoment N (normalCoordinate v) := by
  classical
  obtain ⟨a,δ,ha,hd,hsl,hsp⟩ := choose_cut_fraction v hv k
  obtain ⟨κ,hκ,cost⟩ := physical_jump_cost v hv
  let I := ↥(activeLanes v k a)
  let lane : I ↪ Fin 3 := ⟨Subtype.val,Subtype.val_injective⟩
  let π := pivotOrder k a
  let p := normalizedPoints v k ∘ pivotRot a
  let ω := (certificate v k).weight ∘ pivotRot a
  let mass (i : I) : ℝ := ω (lane i).succ
  let m := Fintype.card I
  let b := (6*∑ i, ‖p i‖)^2
  let η := δ/2
  let sep := η*κ/(8*(1+η))
  let K := 2/(1-Real.exp (-sep/4))
  have ηp : 0 < η := by dsimp [η]; positivity
  have sp : 0 < sep := by dsimp [sep]; positivity
  have ep : Real.exp (-sep/4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have Kp : 0 < K := div_pos (by norm_num) (sub_pos.mpr ep)
  have am : a ∈ rowContacts v k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (radialSlack_eq_zero_iff v hv k a).2 ((certificate v k).touches a ha)⟩
  have hc : m = (rowContacts v k).card-1 := by
    change Fintype.card ↥(activeLanes v k a) = _
    rw [Fintype.card_coe,activeLanes_card v k a am]
  have sumeq : (∑ i,mass i) = 1-(certificate v k).weight a := activeMass_eq v hv k a
  have mn (i : I) : 0 ≤ mass i := (certificate v k).simplex.1 _
  have sm : (∑ i,mass i)+3*δ ≤ 1 := by rw [sumeq]; exact hsl
  have spn : 2*δ ≤ ∑ i,mass i := by rw [sumeq]; exact hsp
  have wt : ∑ i,ω i = 1 := (Equiv.sum_comp (pivotRot a) (certificate v k).weight).trans (certificate v k).simplex.2
  let c : ℝ := (δ/2)*(1/2:ℝ)^m*Real.exp (-2*b)/K^4
  have cp : 0 < c := by dsimp [c]; positivity
  obtain ⟨N₀,guards⟩ := large_mesh_guards m hd
  apply lower_extend_finite (fun N => gridMoment N (normalCoordinate v)) (fun N => (N:ℝ)*rowScale v k N) N₀ cp
  · intro N hN _
    refine ⟨gridMoment_pos _ hN,?_⟩
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    unfold rowScale; positivity
  · intro N hn₀
    obtain ⟨hn,gn,gk,gr,g2⟩ := guards N hn₀
    let B := roundedChart N δ mass lane π.symm hd mn sm spn gn gk gr
    have nz : 0 < (N:ℝ) := by exact_mod_cast hn
    have tail : η*(N:ℝ) ≤ (B.tail:ℝ) := by
      change (δ/2)*(N:ℝ) ≤ (⌊δ*(N:ℝ)⌋₊:ℝ)
      nlinarith only [half_le_floor gn]
    have width : (B.width:ℝ) ≤ Real.sqrt (N:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have floors (j : I) : (B.base j:ℝ) ≤ (N:ℝ)*ω (B.lane j).succ ∧
        (N:ℝ)*ω (B.lane j).succ ≤ (B.base j:ℝ)+1 := by
      change (⌊(N:ℝ)*mass j⌋₊:ℝ) ≤ (N:ℝ)*mass j ∧ (N:ℝ)*mass j ≤ (⌊(N:ℝ)*mass j⌋₊:ℝ)+1
      exact ⟨Nat.floor_le (mul_nonneg nz.le (mn j)),(Nat.lt_floor_add_one _).le⟩

    have omitted (j : Fin 3) (no : ∀ i, B.lane i ≠ j) : ω j.succ = 0 := by
      apply omittedLane_weight v hv k a
      intro hj
      exact no (⟨j,hj⟩ : I) rfl
    have ins (j : Face) : normalizedRadius v k^2 - ‖p j-HearingTetrahedra.ContactTypes.mean p ω‖^2 ≥ 0 := by
      calc
        0 ≤ radialSlack v k (pivotRot a j) := radialSlack_nonneg v hv k _
        _ = _ := (pivotSlack v k a j).symm
    have pv : normalizedRadius v k^2 - ‖p 0-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0 := by
      rw [show normalizedRadius v k^2 - ‖p 0-HearingTetrahedra.ContactTypes.mean p ω‖^2 = _ from pivotSlack v k a 0,pivotRot_zero]
      exact (Finset.mem_filter.mp am).2
    have ac (j : I) : normalizedRadius v k^2 - ‖p (B.lane j).succ-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0 := by
      change normalizedRadius v k^2 - ‖p j.val.succ-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0
      rw [show normalizedRadius v k^2 - ‖p j.val.succ-HearingTetrahedra.ContactTypes.mean p ω‖^2 = _ from pivotSlack v k a j.val.succ]
      exact (Finset.mem_filter.mp ((mem_activeLanes v k a j.val).1 j.property)).2
    have geom (x : B.Index) : energy (gridCoeff (normalCoordinate v) (B.time x)) =
        gapExponent p (fun i => (B.durations x i:ℝ)) (N:ℝ) := B.physical_energy v k a x hn rfl
    have box := B.moment_lower (normalCoordinate v) p ω (normalizedRadius v k) ηp hκ tail cost nz wt width floors omitted ins pv ac geom
    have card := rounded_card_lower (N:=N) (k:=m) gn g2
    have gain := lower_ratio_scale (N:ℝ) δ b ((N:ℝ)*normalizedRadius v k^2) K B.origins B.width m Kp card
    have paid := gain.trans box
    change c*((N:ℝ)*rowScale v k N) ≤ _
    simpa only [rowScale,← hc] using paid
  · intro n _
    unfold rowScale; positivity

/-- The desired maximizing lower scale, with no incoming contact-count or energy hypothesis.
Positivity for the finite initial interval is included. -/
theorem physical_grid_winning_lower (v : Face → Point) (hv : AffineIndependent ℝ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      c*((N:ℝ)*winningScale v N) ≤ gridMoment N (normalCoordinate v) := by
  obtain ⟨k,hk,hc⟩ := winningContactCount_attained v
  obtain ⟨c,cp,h⟩ := physical_row_grid_lower v hv k
  refine ⟨c,cp,fun N hn => ?_⟩
  simpa only [rowScale,winningScale,normalizedRadius_winner hk,hc] using h N hn

end HearingTetrahedra.ContactRate
