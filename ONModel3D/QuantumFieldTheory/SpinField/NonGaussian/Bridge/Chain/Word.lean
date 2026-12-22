module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Action
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law

/-! Factor each bridge into the product of bare jumps and its table integral. This is the ordinary normalization even for a zero jump word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {F : Reading I}

def rate (a : I) : List I → ℝ≥0∞
  | [] => 1
  | i::w => ENNReal.ofReal (g.jump a i) * rate i w

def bare (a b : I) : Kernel I
  | [] => 0
  | i::w => if i = a ∧ finish i w = b then rate g i w else 0

def Z (q : I → ℝ) := ENNReal.ofReal (vacuum g q)

omit [DecidableEq I] in
theorem Z_pos (q : I → ℝ) : 0 < Z g q := ENNReal.ofReal_pos.mpr (vacuum_pos ..)

omit [DecidableEq I] in
theorem Z_top (q : I → ℝ) : Z g q ≠ ⊤ := ENNReal.ofReal_ne_top

omit [DecidableEq I] in
theorem measurable_Z : Measurable (Z g) := (continuous_vacuum g).measurable.ennreal_ofReal

omit [Fintype I] in
theorem run_end (hF : Measurable F) (w : List I) (a : I) (h : History I) :
    run g a w (hold (finish a w) (fun t => F (t 0))) h =
      rate g a w * integrate (a::w) F (h 0) := by
  induction w generalizing a h with
  | nil => rw [rate,one_mul]; rfl
  | cons i w ih =>
    rw [run_cons,finish_cons,rate,mul_assoc]
    refine congrArg (_ * ·) ?_
    have he := funext (ih i)
    rw [he,hold_const_mul a _ (f := fun t => integrate (i::w) F (t 0)) ((measurable_integrate (i::w) hF).comp (measurable_pi_apply 0))]
    rfl

theorem bare_word (hF : Measurable F) (q : I → ℝ) (a b : I) (w : List I) :
    bare g a b w * integrate w (Z g * F) q = Z g q * Marked.read g q a b F w := by
  cases w with
  | nil => simp [bare,Marked.read]
  | cons i w =>
    rw [bare,Marked.read]
    split
    · rename_i h
      rw [← h.2]
      rw [show ENNReal.ofReal (vacuum g q) = Z g q from rfl,
        ENNReal.mul_div_cancel (Z_pos g q).ne' (Z_top g q)]
      exact (run_end g ((measurable_Z g).mul hF) w i (initial q)).symm
    simp

theorem bare_act (hF : Measurable F) (q : I → ℝ) (a b : I) :
    act (bare g a b) (Z g * F) q = Z g q * Marked.total g q a b F := by
  simp only [act,bare_word g hF,Marked.total,ENNReal.tsum_mul_left]

theorem bare_vacuum (q : I → ℝ) (a b : I) (w : List I) :
    bare g a b w * integrate w (Z g) q = Z g q * ordinary g q a b w := by
  simpa only [mul_one,Marked.read_one] using
    bare_word g (F := 1) measurable_const q a b w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
