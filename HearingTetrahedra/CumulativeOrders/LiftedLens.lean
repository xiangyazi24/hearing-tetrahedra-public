import HearingTetrahedra.CumulativeOrders.PlanarVariance
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The physical lifted insertion lens
Coordinate-free version of the axial chord and endpoint extrapolation. -/
noncomputable section
namespace HearingTetrahedra.CumulativeOrders.PlanarComparison
open TetraGram ContactTypes
open scoped BigOperators RealInnerProductSpace

/-- The common plane, given without requiring independent generators. -/
def plane (X Z : Point) : Submodule ℝ Point where
  carrier := {p | ∃ b c : ℝ, p=b • X+c • Z}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by module⟩
  smul_mem' := by
    rintro s _ ⟨a,b,rfl⟩
    exact ⟨s*a,s*b,by module⟩

/-- Both generators belong to their plane. -/
theorem generators_mem (X Z : Point) : X ∈ plane X Z ∧ Z ∈ plane X Z :=
  ⟨⟨1,0,by simp⟩,⟨0,1,by simp⟩⟩

/-- Linear coordinates of a combination of independent nonzero anchor rays are unique. -/
theorem independent_coeff {X Z Y : Point}
    (h : AffineIndependent ℝ (![0,X,Z,Y] : Fin 4 → Point)) (a b c : ℝ)
    (he : a • X + b • Z + c • Y = 0) : a=0 ∧ b=0 ∧ c=0 := by
  let n : Fin 4 → ℝ := ![-a-b-c,a,b,c]
  have hs : (∑ i, n i) = 0 := by
    simp [n,Fin.sum_univ_four]
    ring
  have hm : (∑ i, n i • (![0,X,Z,Y] : Fin 4 → Point) i) = 0 := by
    simpa [n,Fin.sum_univ_four] using he
  have h' := h.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := n) hs hm
  exact ⟨h' 1 (Finset.mem_univ _),h' 2 (Finset.mem_univ _),h' 3 (Finset.mem_univ _)⟩

/-- Independence excludes zero axis length and a coplanar fourth point. -/
theorem strict_plane {X Z Y : Point}
    (h : AffineIndependent ℝ (![0,X,Z,Y] : Fin 4 → Point)) :
    Z≠0 ∧ Y∉plane X Z := by
  constructor
  · intro he
    have hh := independent_coeff h 0 1 0 (by simp [he]); linarith [hh.2.1]
  · rintro ⟨a,b,he⟩
    have hh := independent_coeff h a b (-1) (by rw [he]; module)
    linarith [hh.2.2]

/-- A lifted variable is the planar projection with the independent squared norm. -/
def inLens (K : Submodule ℝ Point) (Z O u : Point) (t : ℝ) : Prop :=
  u∈K ∧ ‖u‖^2 ≤ t ∧ t ≤ 2*⟪u,O⟫ ∧ t ≤ 2*⟪u,Z-O⟫

/-- Affine functional of the projected vector and the lifted scalar. -/
def lin (d : ℝ) (D : Point) (c : ℝ) (u : Point) (t : ℝ) : ℝ :=
  d + ⟪u,D⟫ + c*t

/-- The norm along an axial line. -/
theorem norm_line (u z : Point) (s : ℝ) :
    ‖u+s • z‖^2 = ‖u‖^2 + 2*s*⟪u,z⟫ + s^2*‖z‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- Quadratic epigraph chords have parameters of opposite signs. -/
theorem chord_roots (a b g : ℝ) (ha : 0<a) (hg : 0<g) :
    ∃ l u : ℝ, l<0 ∧ 0<u ∧ a*l^2+b*l=g ∧ a*u^2+b*u=g := by
  let B := b/a
  let G := g/a
  have hG : 0<G := div_pos hg ha
  let t := Real.sqrt (B^2+4*G)
  have hs : t^2 = B^2+4*G := Real.sq_sqrt (by positivity)
  have ht : 0≤t := Real.sqrt_nonneg _
  have hp : 0<(t-B)*(t+B) := by nlinarith only [hs,hG]
  obtain ⟨h₁,h₂⟩ : 0<t-B ∧ 0<t+B := by
    rcases mul_pos_iff.mp hp with h|h
    · exact h
    · linarith [h.1,h.2]
  have hab : a*B=b := by dsimp [B]; field_simp [ha.ne']
  have hag : a*G=g := by dsimp [G]; field_simp [ha.ne']
  have scale (v : ℝ) (e : v^2+B*v=G) : a*v^2+b*v=g := by
    calc _ = a*(v^2+B*v) := by rw [mul_add,← mul_assoc,hab]
         _ = g := by rw [e,hag]
  refine ⟨(-B-t)/2,(-B+t)/2,by linarith,by linarith,scale _ ?_,scale _ ?_⟩ <;>
    nlinarith only [hs]

/-- Every lifted point is dominated by the two planar ends of its axial chord. -/
theorem physical_lens_bound {K : Submodule ℝ Point} {Z O D : Point} {d c B : ℝ}
    (hz : Z∈K) (hn : Z≠0) (heq : 2*⟪Z,O⟫=‖Z‖^2)
    (hb : ∀ p : Point, inLens K Z O p (‖p‖^2) → lin d D c p (‖p‖^2)≤B)
    {u : Point} {t : ℝ} (h : inLens K Z O u t) : lin d D c u t ≤ B := by
  obtain ⟨hu,hh,hL,hR⟩ := h
  rcases eq_or_lt_of_le hh with eq | lt
  · subst t
    exact hb u ⟨hu,le_rfl,hL,hR⟩
  · have hd : 0<‖Z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
    obtain ⟨l,v,hl,hv,el,ev⟩ := chord_roots (‖Z‖^2) (2*⟪u,Z⟫-‖Z‖^2)
      (t-‖u‖^2) hd (sub_pos.mpr lt)
    have hrhs : 2*⟪Z,Z-O⟫=‖Z‖^2 := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]; linarith
    have bound (s : ℝ) (es : ‖Z‖^2*s^2+(2*⟪u,Z⟫-‖Z‖^2)*s=t-‖u‖^2) :
        lin d D c u t + s*(⟪Z,D⟫+c*‖Z‖^2) ≤ B := by
      have hnorm : ‖u+s • Z‖^2=t+s*‖Z‖^2 := by rw [norm_line]; linarith only [es]
      have hl' : inLens K Z O (u+s • Z) (‖u+s • Z‖^2) := by
        refine ⟨K.add_mem hu (K.smul_mem s hz),le_rfl,?_,?_⟩ <;>
          rw [hnorm,inner_add_left,real_inner_smul_left]
        · nlinarith only [hL,congrArg (fun x : ℝ => s*x) heq]
        · nlinarith only [hR,congrArg (fun x : ℝ => s*x) hrhs]
      have ht' := hb _ hl'
      rw [hnorm] at ht'
      simp only [lin,inner_add_left,real_inner_smul_left] at ht' ⊢
      linarith only [ht']
    by_cases hp : 0≤⟪Z,D⟫+c*‖Z‖^2
    · exact (le_add_of_nonneg_right (mul_nonneg hv.le hp)).trans (bound v ev)
    · exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hl.le
        (le_of_not_ge hp))).trans (bound l el)

/-- A peak at strictly positive lifted height has the same value at either
collapsed insertion, whose two linear slacks are zero. -/
theorem physical_peak {K : Submodule ℝ Point} {Z O D : Point} {d c B : ℝ}
    (hz : Z∈K) (hn : Z≠0) (heq : 2*⟪Z,O⟫=‖Z‖^2)
    (hb : ∀ p : Point, inLens K Z O p (‖p‖^2) → lin d D c p (‖p‖^2)≤B)
    {u : Point} {t : ℝ} (h : inLens K Z O u t) (hg : ‖u‖^2<t)
    (hp : lin d D c u t=B) (e : Point) (he : e∈K)
    (he₁ : 2*⟪e,O⟫=‖e‖^2) (he₂ : 2*⟪e,Z-O⟫=‖e‖^2) :
    lin d D c e (‖e‖^2)=B := by
  let g := t-‖u‖^2
  let k := ‖u-e‖^2
  let s := g/(1+k)
  have hg' : 0<g := sub_pos.mpr hg
  have hk : 0≤k := sq_nonneg _
  have hden : 0<1+k := by linarith
  have hs : 0<s := div_pos hg' hden
  have hsp : 0≤1+s := by linarith
  have hr : g-s*k=s := by
    dsimp [s]
    field_simp [hden.ne']
    ring
  let p := u+s • (u-e)
  let t' := t+s*(t-‖e‖^2)
  have hgap : t'-‖p‖^2=(1+s)*(g-s*k) := by
    dsimp [t',p,g,k]
    rw [norm_line,norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq]; ring
  have H : inLens K Z O p t' := by
    refine ⟨K.add_mem h.1 (K.smul_mem s (K.sub_mem h.1 he)),?_,?_,?_⟩
    · rw [hr] at hgap
      linarith only [hgap,mul_nonneg hsp hs.le]
    · dsimp [p,t']; rw [inner_add_left,real_inner_smul_left,inner_sub_left]
      nlinarith only [mul_le_mul_of_nonneg_left h.2.2.1 hsp,
        congrArg (fun x : ℝ => s*x) he₁]
    · dsimp [p,t']; rw [inner_add_left,real_inner_smul_left,inner_sub_left]
      nlinarith only [mul_le_mul_of_nonneg_left h.2.2.2 hsp,
        congrArg (fun x : ℝ => s*x) he₂]
  have htop := physical_lens_bound hz hn heq hb H
  have hend := hb e ⟨he,le_rfl,he₁.ge,he₂.ge⟩
  have hlin : lin d D c p t' = (1+s)*lin d D c u t-s*lin d D c e (‖e‖^2) := by
    dsimp [lin,p,t']; rw [inner_add_left,real_inner_smul_left,inner_sub_left]; ring
  rw [hlin,hp] at htop
  apply le_antisymm hend
  by_contra! hl
  nlinarith only [htop,mul_pos hs (sub_pos.mpr hl)]

end HearingTetrahedra.CumulativeOrders.PlanarComparison
