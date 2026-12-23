import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # Normalized weights of the first-active rows

Algebra of the weights and their positivity. The localized trace and the evaluation of its
kernel are in the wave modules. -/

noncomputable section
namespace HearingTetrahedra.ActiveRow

/-- The condition `Q < 1` is not needed when the skew is less than one. -/
structure Key where
  Q : ℝ
  skew : ℝ
  angle : ℝ
  Qpos : 0 < Q
  Qle : Q ≤ 1
  skewPos : 0 < skew
  skewLe : skew ≤ 1
  anglePos : 0 < angle
  angleLt : angle < Real.pi
  active : ∀ n : ℤ, Real.pi / angle ≠ (n : ℝ)

/-- The reciprocal opening parameter \(\nu=\pi/\beta\), nonintegral by `active`. -/
def Key.nu (k : Key) : ℝ := Real.pi / k.angle

/-- The transverse offset \(C_0\) in the two angular summands. -/
def Key.c₀ (k : Key) : ℝ :=
  Real.sqrt ((1-k.Q^2)*(1-k.skew^2)) / k.Q

/-- The angular scale \(C_1=\sigma/Q\) in the running key. -/
def Key.c₁ (k : Key) : ℝ := k.skew / k.Q

/-- The signed wedge numerator \(e_\nu\). -/
def Key.e (k : Key) : ℝ := -k.nu * Real.sin (Real.pi*k.nu) / (2*Real.pi)

/-- The cosine denominator in the wedge kernel. -/
def Key.den (k : Key) (t : ℝ) : ℝ :=
  Real.cos (2*k.nu*Real.arctan t) - Real.cos (Real.pi*k.nu)

/-- The wedge kernel away from its poles; running poles belong to the external germ. -/
def Key.wedge (k : Key) (t : ℝ) : ℝ := k.e / k.den t

/-- The azimuth is chosen in the tangent chart (take the smaller
    complementary subangle). Poles use the angular finite part. -/
inductive Frozen (k : Key) where
  | regular (φ : ℝ) (chart : |φ| < Real.pi/2)
      (h : k.den (Real.tan φ) ≠ 0)
  | pole (φ : ℝ) (chart : |φ| < Real.pi/2)
      (h : k.den (Real.tan φ) = 0)

/-- The regular wedge value or the independent-angular-variable finite part
at a simple frozen pole. -/
def Frozen.value {k : Key} : Frozen k → ℝ
  | .regular φ _ _ => k.wedge (Real.tan φ)
  | .pole _ _ _ =>
      k.e * Real.cos (Real.pi*k.nu) / (2*(1-(Real.cos (Real.pi*k.nu))^2))

/-- Whether the frozen number is an ordinary nonpole value. -/
def Frozen.isRegular {k : Key} : Frozen k → Prop
  | .regular _ _ _ => True
  | .pole _ _ _ => False

/-- Whether the frozen number is the finite part at a simple pole. -/
def Frozen.isPole {k : Key} : Frozen k → Prop
  | .regular _ _ _ => False
  | .pole _ _ _ => True

/-- Whether the frozen value is the ordinary planar wall value at angle zero. -/
def Frozen.isZeroAngle {k : Key} : Frozen k → Prop
  | .regular φ _ _ => φ = 0
  | .pole _ _ _ => False

/-- The five kinds of rows. For planar rows the ordinary case and the cap are distinguished, and for
rows of the altitude carrier the two endpoints. -/
inductive Slot where
  | c3 | ordinaryPlanar | ordinaryHA | apex | capPlanar | tieI | tieK
  deriving DecidableEq

/-- One row: its kind, its key, its constant term, and the condition on the key that belongs to the
kind. -/
structure Row where
  owner : Slot
  key : Key
  fixed : Frozen key
  shape : match owner with
    | .c3 => key.Q < 1
    | .ordinaryPlanar | .capPlanar =>
        key.Q < 1 ∧ key.skew = 1 ∧ fixed.isZeroAngle
    | .ordinaryHA =>
        key.Q = 1 ∧ Real.pi/3 < key.angle ∧ key.angle < Real.pi/2 ∧ fixed.isRegular
    | .apex =>
        key.Q < 1 ∧ key.skew = 1 ∧ Real.pi/3 < key.angle ∧ key.angle < Real.pi/2
    | .tieI | .tieK =>
        key.Q = 1 ∧ Real.pi/3 < key.angle ∧ key.angle < Real.pi/2 ∧ fixed.isPole

/-- The signed amplitude of a row of the given kind. The exterior of a tied row has `N = 2`; the
contribution with `N = 5` of the adjacent glide is not included. -/
def Slot.amplitude : Slot → ℝ
  | .c3 => 1 + 1
  | .ordinaryPlanar | .capPlanar => (1/2 : ℝ) + 1/2
  | .ordinaryHA => 1
  | .apex | .tieI | .tieK => (-1)^2

/-- The multiplicity of a row of the given kind: two for a two-mirror row, which has two directions,
and one otherwise. -/
def Slot.weight : Slot → ℕ
  | .c3 => 2
  | _ => 1

/-- The amplitude is equal to the multiplicity. -/
theorem Slot.amplitude_eq (s : Slot) : s.amplitude = (s.weight : ℝ) := by
  cases s <;> norm_num [Slot.amplitude, Slot.weight]

/-- The physical key has positive denominator \(Q\sigma\). -/
theorem Key.denominator_pos (k : Key) : 0 < k.Q * k.skew :=
  mul_pos k.Qpos k.skewPos

/-- The coefficient \(w/(Q\sigma)\) multiplying both varying and frozen parts. -/
def Row.coeff (r : Row) : ℝ := r.owner.amplitude / (r.key.Q*r.key.skew)

namespace TiedRowGeometry

variable {r : Row}

end TiedRowGeometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The contribution of a row: its coefficient times the difference of the varying germ `V` of the
key and the constant term. -/
def Row.term (r : Row) (V : Key → E) (oneG : E) : E :=
  r.coeff • (V r.key - r.fixed.value • oneG)

/-- The contribution of a row is the sum of its varying and its constant part. -/
theorem Row.term_split (r : Row) (V : Key → E) (oneG : E) :
    r.term V oneG = r.coeff • V r.key - (r.coeff*r.fixed.value) • oneG := by
  simp only [Row.term, smul_sub, smul_smul]

end HearingTetrahedra.ActiveRow
