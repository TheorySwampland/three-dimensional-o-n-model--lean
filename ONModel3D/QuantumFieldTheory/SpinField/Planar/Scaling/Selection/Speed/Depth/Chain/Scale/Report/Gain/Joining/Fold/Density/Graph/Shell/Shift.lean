module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shift a boundary response before summing over the intervening shells. A centered leg starts at shell zero and either exposed template starts at shell one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell

open Filter Network MeasureTheory
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Real (exp log)
open scoped Topology

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables} {δ : ℝ} {b : P → ℝ}
    {Y : F.Quantity o P}


def jump (k : ℕ) (out : Bool) (d j : ℕ) : ℤ :=
  if out then ((k*(j+d):ℕ):ℤ) else -((k*(j+d):ℕ):ℤ)

theorem jump_size (k : ℕ) (out : Bool) (d j : ℕ) :
    (jump k out d j).natAbs = k*(j+d) := by
  unfold jump
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast]

theorem jump_price (h : Margin F δ) (out : Bool) (d j : ℕ) :
    ((Time.discount F δ) ^ (jump F.long out d j).natAbs)⁻¹ ≤ (3/2:ℝ)^d * (3/2:ℝ)^j := by
  have he : log F.ratio.val = (F.long:ℝ) * log F.period := Real.log_pow _ _
  have hh := h.shell
  rw [he] at hh
  have h₀ : 0 < (3/2:ℝ) := by norm_num
  rw [jump_size,Time.discount,← Real.exp_natCast_mul,← Real.exp_neg,← pow_add,
    ← Real.exp_log h₀,← Real.exp_natCast_mul,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ d+j by positivity)]

def shift (h : Margin F δ) (hy : Timed F (Time.discount F δ) b Y)
    (hb : Measurable b) (hp : ∀ p, 0 < b p) (out : Bool) (d : ℕ) :
    Timed F (Time.discount F δ) (stretch b) (Y.pull Prod.fst measurable_fst) := by
  let e : P × ℕ → ℤ := fun p => jump F.long out d p.2
  have he : Measurable e := (measurable_from_nat (f := jump F.long out d)).comp measurable_snd
  have hc : Measurable (Time.cost (Time.discount F δ) e) :=
    (measurable_of_countable (fun i : ℤ => ((Time.discount F δ) ^ i.natAbs)⁻¹)).comp he
  have hb' : Measurable (stretch b) := (hb.comp measurable_fst).mul
    ((measurable_from_nat (f := fun i : ℕ => (3/2:ℝ)^i)).comp measurable_snd)
  have hs : ∀ p, 0 < stretch b p := fun p =>
    mul_pos (hp _) (pow_pos (by norm_num) _)
  refine ((hy.pull Prod.fst measurable_fst).shift h.unit he).reprice
    ((hb.comp measurable_fst).mul hc) hb' hs (show 0 ≤ (3/2:ℝ)^d by positivity) ?_
  intro p
  change |b p.1 * ((Time.discount F δ) ^ (jump F.long out d p.2).natAbs)⁻¹| ≤
    (3/2:ℝ)^d * (b p.1 * (3/2:ℝ)^p.2)
  rw [abs_of_pos (mul_pos (hp _) (inv_pos.mpr (pow_pos h.unit.1 _))),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (jump_price h out d p.2) (hp _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell
end
