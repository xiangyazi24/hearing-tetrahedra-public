import HearingTetrahedra.ContactTypes.PairDefect

/-!
# Intrinsic winner counts on independently optimized rows

The geometric label is not an input to the change-of-chart operation.

Intrinsic support signatures.
-/
noncomputable section
namespace HearingTetrahedra.ContactTypes
open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace
open Classical

/-- Indices with strictly positive optimal barycentric weight. -/
def posSet {p : Face → Point} (g : Row p) : Finset Face :=
  Finset.univ.filter (fun i => 0 < g.weight i)

/-- Number of positive coordinates in an optimal row. -/
def posCount {p : Face → Point} (g : Row p) : ℕ := (posSet g).card

/-- Rows whose attained radius is maximal among all three attained radii. -/
def winSet (P : Fin 3 → Face → Point) (g : ∀ k, Row (P k)) : Finset (Fin 3) :=
  Finset.univ.filter (fun k => ∀ j, (g j).radius ≤ (g k).radius)

/-- Maximizing rows with every vertex on their minimum sphere. -/
def fullRows (P : Fin 3 → Face → Point) (g : ∀ k, Row (P k)) : Finset (Fin 3) :=
  (winSet P g).filter (fun k => ∀ i, ‖P k i - mean (P k) (g k).weight‖ = (g k).radius)

/-- The three intrinsic counts: positive coordinates per winner, winners, and full winners. -/
def Sig (P : Fin 3 → Face → Point) (g : ∀ k, Row (P k)) (t m c : ℕ) : Prop :=
  (∀ k ∈ winSet P g, posCount (g k) = t) ∧ (winSet P g).card = m ∧ (fullRows P g).card = c

/-- Membership in the maximizing-row set is the pointwise radius comparison. -/
theorem mem_winSet {P : Fin 3 → Face → Point} {g : ∀ k, Row (P k)} {k : Fin 3} :
    k ∈ winSet P g ↔ ∀ j, (g j).radius ≤ (g k).radius := by simp [winSet]

/-- A full winner is a maximizing row with all four vertices on its sphere. -/
theorem mem_fullRows {P : Fin 3 → Face → Point} {g : ∀ k, Row (P k)} {k : Fin 3} :
    k ∈ fullRows P g ↔ k ∈ winSet P g ∧ ∀ i, ‖P k i - mean (P k) (g k).weight‖ = (g k).radius := by
  simp [fullRows]

/-- Two equal maximal radii and one strictly smaller radius give exactly two winners. -/
theorem two_winners (P : Fin 3 → Face → Point) (g : ∀ k, Row (P k)) (R : ℝ)
    (h0 : (g 0).radius = R) (h1 : (g 1).radius = R) (h2 : (g 2).radius < R) :
    winSet P g = {0, 1} := by
  ext k
  rw [mem_winSet]
  fin_cases k
  · constructor
    · intro _; simp
    · intro _ j
      fin_cases j <;> simp_all
      all_goals exact h2.le
  · constructor
    · intro _; simp
    · intro _ j
      fin_cases j <;> simp_all
      all_goals exact h2.le
  · constructor
    · intro H
      have hh := H 0
      change (g 0).radius ≤ (g 2).radius at hh
      exfalso
      linarith
    · simp

/-- If all three radii equal the same value, every row is a winner. -/
theorem all_winners (P : Fin 3 → Face → Point) (g : ∀ k, Row (P k)) (R : ℝ)
    (h : ∀ k, (g k).radius = R) : winSet P g = Finset.univ := by
  ext k
  simp [mem_winSet, h]

/-- Counts under a bijection: no enumeration of face permutations. -/
private theorem card_via_perm {ι : Type*} [DecidableEq ι]
    (e : Equiv.Perm ι) (S T : Finset ι) (h : ∀ x, x ∈ S ↔ e x ∈ T) : S.card = T.card := by
  have he : S.map e.toEmbedding = T := by
    ext y
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h x).mp hx
    · intro hy
      exact ⟨e.symm y, (h _).mpr (by simpa using hy), e.apply_symm_apply y⟩
  rw [← he, Finset.card_map]

/-- Signed chart transport preserves all three intrinsic signature counts. -/
theorem sig_to_physical (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    {t m c : ℕ} (H : Sig (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ)) g t m c) :
    Sig (points v) (certificate v) t m c := by
  let P := CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ)
  obtain ⟨π,F⟩ := chart_fields v hv σ g
  have rad (k) : (g k).radius = (certificate v (π k)).radius := (F k).choose_spec.1
  have win (k) : k ∈ winSet P g ↔ π k ∈ winSet (points v) (certificate v) := by
    rw [mem_winSet, mem_winSet]
    constructor
    · intro h j
      have e := h (π.symm j)
      rw [rad,rad,π.apply_symm_apply] at e
      exact e
    · intro h j
      have e := h (π j)
      rw [← rad,← rad] at e
      exact e
  have full (k) : k ∈ fullRows P g ↔ π k ∈ fullRows (points v) (certificate v) := by
    obtain ⟨τ,hr,_,hd⟩ := F k
    rw [mem_fullRows, mem_fullRows, win]
    apply and_congr_right
    intro _
    constructor
    · intro h j
      have hj := h (τ.symm j)
      change ‖CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k (τ.symm j) - mean (P k) (g k).weight‖ = _ at hj
      rw [hd,hr,τ.apply_symm_apply] at hj
      exact hj
    · intro h j
      have hj := h (τ j)
      rw [← hd,← hr] at hj
      exact hj
  have pc (k) : posCount (g k) = posCount (certificate v (π k)) := by
    obtain ⟨τ,_,hw,_⟩ := F k
    exact card_via_perm τ _ _ (fun i => by simp [posSet,hw])
  refine ⟨?_, (card_via_perm π _ _ win).symm.trans H.2.1,
    (card_via_perm π _ _ full).symm.trans H.2.2⟩
  intro j hj
  have W : π.symm j ∈ winSet P g := (win _).mpr (by simpa using hj)
  have e := H.1 (π.symm j) W
  rw [pc,π.apply_symm_apply] at e
  exact e

/-- Face order identifying each stored cumulative row with a return chart. -/
private def chartArg : Fin 3 → Equiv.Perm Face :=
  ![Equiv.refl _, Equiv.swap 2 3, (Equiv.swap 1 2).trans (Equiv.swap 1 3)]

/-- Every relabeled physical cumulative row remains affinely independent. -/
theorem chart_indep_rows (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (k : Fin 3) :
    AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k) := by
  have e : CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k = supportChart (steps v) ((chartArg k).trans σ) := by
    have hb := relabel_balance v σ
    have hlast := eq_neg_of_add_eq_zero_right hb
    funext j
    fin_cases k <;> fin_cases j <;>
      simp [CumulativeOrders.cumulativeOrdersOfSteps,CumulativeOrders.cumulativeOrders,supportChart,chartArg,Equiv.swap_apply_def,
        Matrix.cons_val,hlast]
  rw [e]
  exact areaChart_independent v hv _

/-- Only the positive triangle charges contribute, even if the extra point touches. -/
theorem triple_weights {X Z O Y : Point} {R : ℝ}
    (hi : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (g : Row (![0,X,Z,Y] : Face → Point))
    (B : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R) (hY : ‖Y-O‖ ≤ R) :
    posCount g = 3 := by
  obtain ⟨hs,w,hw,hm,hO⟩ := B
  let p : Face → Point := ![0,X,Z,Y]
  let u : Face → ℝ := ![w 0,w 1,w 2,0]
  have hc : mean p u = O := by
    simpa [mean,p,u,Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val] using hO
  let b : Row p := {
    weight := u
    simplex := ⟨by intro i; fin_cases i
                   · exact (hw 0).le
                   · exact (hw 1).le
                   · exact (hw 2).le
                   · exact le_rfl,
      by simpa [u,Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val] using hm⟩
    radius := R
    encloses := by
      intro i; rw [hc]; fin_cases i
      · exact (hs 0).le
      · exact (hs 1).le
      · exact (hs 2).le
      · exact hY
    touches := by
      intro i h; rw [hc]; fin_cases i
      · exact hs 0
      · exact hs 1
      · exact hs 2
      · exact False.elim ((lt_irrefl 0) h) }
  have he : g.weight = u := g.weight_eq hi b
  have H : posSet g = ({0,1,2} : Finset Face) := by
    ext j
    fin_cases j <;> simp [posSet,he,u,Matrix.cons_val,hw]
  change (posSet g).card = 3
  rw [H]
  decide

/-- An explicit midpoint certificate from endpoints u,t and the enclosing guards. -/
theorem midpoint_weights_at {p : Face → Point} (hi : AffineIndependent ℝ p)
    (g : Row p) (a b : Face) (hab : a ≠ b) (h0 : p a = 0) {M : Point} {R : ℝ}
    (hM : (1/2 : ℝ) • p b = M) (hen : CumulativeOrders.Encloses p M R)
    (ha : ‖p a - M‖ = R) (hb : ‖p b - M‖ = R) :
    g.weight = fun i => if i=a ∨ i=b then 1/2 else 0 := by
  let u : Face → ℝ := fun i => if i=a ∨ i=b then 1/2 else 0
  have ueq (i : Face) : u i = (if i=a then 1/2 else 0) + (if i=b then 1/2 else 0) := by
    by_cases h : i=a <;> by_cases k : i=b <;> simp_all [u]
  have unit : ∑ i, u i = 1 := by simp [ueq,Finset.sum_add_distrib] ; norm_num
  have mc : mean p u = M := by
    have he (i : Face) : u i • p i =
        (if i=a then (1/2:ℝ) • p i else 0) + (if i=b then (1/2:ℝ) • p i else 0) := by
      rw [ueq,add_smul]
      by_cases H : i=a <;> by_cases K : i=b <;> simp [H,K]
    simpa [mean,he,Finset.sum_add_distrib,h0] using hM
  let other : Row p := {
    weight := u
    simplex := ⟨by intro i; dsimp [u]; split <;> norm_num, unit⟩
    radius := R
    encloses := by simpa only [mc] using hen
    touches := by
      intro i h
      rw [mc]
      by_cases e : i=a ∨ i=b
      · rcases e with rfl|rfl
        · exact ha
        · exact hb
      · simp [u,e] at h }
  exact g.weight_eq hi other

/-- Midpoint enclosure and affine-unique weights give positive support size two. -/
private theorem midpoint_count {p : Face → Point} (hi : AffineIndependent ℝ p)
    (g : Row p) (b : Face) (hne : (0:Face) ≠ b) (h0 : p 0 = 0)
    (hen : CumulativeOrders.Encloses p ((1/2 : ℝ) • p b) (‖p b‖/2)) : posCount g = 2 := by
  let M := (1/2:ℝ) • p b
  have hM : p b-M=M := by dsimp [M]; module
  have ha : ‖p 0-M‖ = ‖p b‖/2 := by simpa [M,h0] using half_norm (p b)
  have hb : ‖p b-M‖ = ‖p b‖/2 := by rw [hM]; exact half_norm _
  have hw := midpoint_weights_at hi g 0 b hne h0 rfl hen ha hb
  have H : posSet g = {0,b} := by
    ext i
    by_cases h : i=0 ∨ i=b
    · rcases h with rfl | rfl <;> simp [posSet,hw]
    · obtain ⟨h0,hb'⟩ := not_or.mp h
      simp [posSet,hw,h0,hb']
  change (posSet g).card=2
  rw [H]; simp [hne]

/-- A midpoint-enclosed grouped diameter row has exactly two half weights. -/
theorem segment02_weights {X Z Y : Point} (hi : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (g : Row (![0,X,Z,Y] : Face → Point)) (hx : ‖X-(1/2:ℝ) • Z‖ ≤ ‖Z‖/2)
    (hy : ‖Y-(1/2:ℝ) • Z‖ ≤ ‖Z‖/2) : posCount g = 2 := by
  apply midpoint_count hi g 2 (by decide) rfl
  obtain ⟨hr,hc⟩ := midpoint_fields hx hy g
  change CumulativeOrders.Encloses (![0,X,Z,Y] : Face → Point) ((1/2:ℝ) • Z) (‖Z‖/2)
  rw [← hc, ← hr]
  exact g.encloses

/-- A singleton row enclosed by its midpoint has exactly two half weights. -/
theorem segment12_weights {a b c : Point} (hi : AffineIndependent ℝ (adjacentRow a b c))
    (g : Row (adjacentRow a b c)) (hb : excess a b ≤ 0) (hc : excess a c ≤ 0) :
    posCount g = 2 := by
  apply midpoint_count hi g 1 (by decide) rfl
  have h0 : ‖(0:Point)-(1/2:ℝ) • a‖ = ‖a‖/2 := by simpa using half_norm a
  have h1 : ‖a-(1/2:ℝ) • a‖ = ‖a‖/2 := by
    rw [show a-(1/2:ℝ) • a = (1/2:ℝ) • a by module]; exact half_norm _
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact (neighbor_excess a b).1.mpr hb
  · exact (neighbor_excess a c).2.1.mpr hc

/-- A strict type has four positive coordinates on every winner and every winner full. -/
theorem strict_signature {v : Face → Point} {m : ℕ} (h : Interior v m) :
    Sig (points v) (certificate v) 4 m m := by
  have hp (k) (hk : k ∈ winSet (points v) (certificate v)) : ∀ i, 0 < (certificate v k).weight i :=
    h.2 k hk
  have hf : fullRows (points v) (certificate v) = winSet (points v) (certificate v) := by
    ext k
    rw [mem_fullRows]
    exact ⟨And.left,fun hk => ⟨hk,fun i => (certificate v k).touches i (hp k hk i)⟩⟩
  have hc : (fullRows (points v) (certificate v)).card = m := by rw [hf]; exact h.1
  refine ⟨?_,h.1,hc⟩
  intro k hk
  have e : posSet (certificate v k) = Finset.univ := by ext i; simp [posSet,hp k hk i]
  simp [posCount,e]

end HearingTetrahedra.ContactTypes
