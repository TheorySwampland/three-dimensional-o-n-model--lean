module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The same complex disk that defines the finite trials pays for
erasing prices. Its pointwise first-order estimate gives a symmetric
exponential interval even at cells just above the price floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.TreeLaw

open MeasureTheory
open Recovery.Letter (Word)
open Real (exp)
open Translation (Tilt)

variable {B : Type} [MeasurableSpace B] {m : ℕ}
    {T : Tilt (Word B m)} {δ D t : ℝ}

def chartPrice (h : T.Disk δ D) (ht : |t| < δ) (R N : ℕ) :=
  (Experiment.Prices.ofTilt (Experiment.Layout.forest m (T.zone ∪ box R) ∅ N)
    T t (fun z _ y => h.half ht z y)).atLayer

private theorem both {x u : ℝ} (hu : 0 ≤ u) (hx : 1/2 ≤ x)
    (he : |x-1| ≤ u) : x ∈ Set.Icc (exp (-(2*u))) (exp (2*u)) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  refine ⟨?_,by linarith only [h₂,hu,Real.add_one_le_exp (2*u)]⟩
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*u))
    (le_trans (by norm_num) hx))
  linarith only [h₁,mul_le_mul_of_nonneg_left hx hu]

theorem payment (h : T.Disk δ D) (ht : |t| < δ) (R N : ℕ)
    (z : ↥(T.zone ∪ box R)) (w : Word B m) :
    (chartPrice h ht R N).factor z w ∈ Set.Icc (exp (-(2*(D*|t|)))) (exp (2*(D*|t|))) := by
  have hz : (t:ℂ) ∈ Metric.ball 0 δ := by simpa [Real.norm_eq_abs] using ht
  refine both (mul_nonneg h.price (abs_nonneg _)) (h.half ht z.val w).1 ?_
  change |(1 + T.u z.val w t).re - 1| ≤ _
  rw [Complex.add_re,Complex.one_re,add_sub_cancel_left]
  simpa using (Complex.abs_re_le_norm _).trans (h.bound z.val w _ hz)

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
