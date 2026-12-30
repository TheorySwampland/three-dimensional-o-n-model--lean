module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Widths between zero and one, and weights which grow exponentially with
the width. A factor is kept only where it pays the change of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology

/-- The widths between zero and one, as a discrete set of parameters. -/
def Wide : Type := ↥(Icc (0:ℝ) 1)

instance : MeasurableSpace Wide := ⊤

def Wide.val (u : Wide) : ℝ := Subtype.val u
def Wide.width (u : Wide) : Width := Subtype.val u

theorem Wide.nonneg (u : Wide) : 0 ≤ u.val := u.property.1
theorem Wide.le_one (u : Wide) : u.val ≤ 1 := u.property.2
theorem Wide.measurable_val : Measurable Wide.val := measurable_from_top
theorem Wide.measurable_width : Measurable Wide.width := measurable_from_top

variable {P Q Y : Type*} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace Y]

/-- A positive weight which grows exponentially with the width. -/
structure Weight (P : Type*) [MeasurableSpace P] where
  amp : P → ℝ
  size : P → ℝ
  amp_measurable : Measurable amp
  size_measurable : Measurable size
  pos : ∀ p, 0 < amp p

namespace Weight

def level (a : Weight P) (u : Wide) (p : P) : ℝ := a.amp p * Real.exp (u.val * a.size p)

theorem level_pos (a : Weight P) (u : Wide) (p : P) : 0 < a.level u p := mul_pos (a.pos p) (Real.exp_pos _)

theorem measurable_level (a : Weight P) : Measurable fun q : Wide × P => a.level q.1 q.2 :=
  (a.amp_measurable.comp measurable_snd).mul
    ((Wide.measurable_val.comp measurable_fst).mul (a.size_measurable.comp measurable_snd)).exp

def one : Weight P := ⟨fun _ => 1,fun _ => 0,measurable_const,measurable_const,fun _ => one_pos⟩

theorem one_level (u : Wide) (p : P) : (one : Weight P).level u p = 1 := by
  change (1:ℝ) * Real.exp (_ * 0) = 1
  rw [mul_zero,Real.exp_zero,one_mul]

def pull (a : Weight Q) (σ : P → Q) (hσ : Measurable σ) : Weight P :=
  ⟨a.amp ∘ σ,a.size ∘ σ,a.amp_measurable.comp hσ,a.size_measurable.comp hσ,fun _ => a.pos _⟩

def mul (a c : Weight P) : Weight P :=
  ⟨fun p => a.amp p * c.amp p,fun p => a.size p + c.size p,a.amp_measurable.mul c.amp_measurable,
    a.size_measurable.add c.size_measurable,fun p => mul_pos (a.pos p) (c.pos p)⟩

theorem mul_level (a c : Weight P) (u : Wide) (p : P) : (a.mul c).level u p = a.level u p * c.level u p := by
  change a.amp p * c.amp p * Real.exp (u.val * (a.size p + c.size p)) =
    a.amp p * Real.exp (u.val * a.size p) * (c.amp p * Real.exp (u.val * c.size p))
  rw [mul_add,Real.exp_add]
  ring

/-- The weight of a diagram. -/
def diagram (B C : ℝ) (hB : 0 < B) (hC : 0 < C) : Weight Family where
  amp w := C^w.1 * markPrice B^(count w.2)
  size w := expense B w.2
  amp_measurable := measurable_family fun n => (measurable_const (a := C^n)).mul
    ((measurable_from_nat (f := fun m : ℕ => markPrice B^m)).comp measurable_count)
  size_measurable := measurable_family fun _ => measurable_expense B
  pos w := mul_pos (pow_pos hC w.1) (pow_pos (markPrice_pos hB) (count w.2))

theorem diagram_level {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (u : Wide) (w : Family) :
    (diagram B C hB hC).level u w = load B C u.width.val w := rfl

/-- The factor `m` pays the change from the first weight to the second one.
The condition does not depend on the width. -/
def Pays (a c : Weight P) (m : P → ℝ) (K : ℝ) (p : P) : Prop :=
  |m p| * a.amp p * Real.exp (max 0 (a.size p - c.size p)) ≤ K * c.amp p

theorem Pays.level {a c : Weight P} {m : P → ℝ} {K : ℝ} {p : P} (h : Pays a c m K p) (u : Wide) :
    |m p| * a.level u p ≤ K * c.level u p := by
  have h₁ : u.val * a.size p ≤ max 0 (a.size p - c.size p) + u.val * c.size p := by
    have h₂ : u.val * (a.size p - c.size p) ≤ max 0 (a.size p - c.size p) := by
      rcases le_total 0 (a.size p - c.size p) with h | h
      · exact (mul_le_of_le_one_left h u.le_one).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos u.nonneg h).trans (le_max_left _ _)
    linarith only [h₂]
  calc
    _ = (|m p| * a.amp p) * Real.exp (u.val * a.size p) := (mul_assoc _ _ _).symm
    _ ≤ (|m p| * a.amp p) * (Real.exp (max 0 (a.size p - c.size p)) * Real.exp (u.val * c.size p)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (a.pos p).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr h₁
    _ = (|m p| * a.amp p * Real.exp (max 0 (a.size p - c.size p))) * Real.exp (u.val * c.size p) := by ring
    _ ≤ (K * c.amp p) * Real.exp (u.val * c.size p) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := mul_assoc _ _ _

theorem measurableSet_pays (a c : Weight P) {m : P → ℝ} (hm : Measurable m) (K : ℝ) :
    MeasurableSet {p | Pays a c m K p} :=
  measurableSet_le ((((_root_.measurable_norm.comp hm)).mul a.amp_measurable).mul
    (measurable_const.max (a.size_measurable.sub c.size_measurable)).exp) (c.amp_measurable.const_mul K)

open scoped Classical in
/-- Keep a factor only where it pays. -/
def trim (a c : Weight P) (m : P → ℝ) (K : ℝ) (p : P) : ℝ := if Pays a c m K p then m p else 0

theorem measurable_trim (a c : Weight P) {m : P → ℝ} (hm : Measurable m) (K : ℝ) :
    Measurable (trim a c m K) := Measurable.ite (measurableSet_pays a c hm K) hm measurable_const

theorem trim_level (a c : Weight P) (m : P → ℝ) {K : ℝ} (hK : 0 ≤ K) (u : Wide) (p : P) :
    |trim a c m K p * (a.level u p / c.level u p)| ≤ K := by
  have hc := c.level_pos u p
  unfold trim
  split_ifs with h
  · rw [abs_mul,abs_of_pos (div_pos (a.level_pos u p) hc),← mul_div_assoc,div_le_iff₀ hc]
    exact h.level u
  · rw [zero_mul,abs_zero]
    exact hK

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
