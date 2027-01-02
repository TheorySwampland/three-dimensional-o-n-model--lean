module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Band.Flag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Band.Record
import Mathlib.Tactic.Linarith

/-! A bounded prediction is paid at the barrier. Only a rare unbounded remainder reads the original inner variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open MeasureTheory Filter
open Chain.Scale.Report.Gain.Joining.Precision
open Forest (value)
open scoped Classical

variable {Ω : Type} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {H X : Ω → ℝ} {b M ε : ℝ}

variable [IsFiniteMeasure μ]

theorem flag_cut (hx : Measurable X) (hi : MemLp X 2 μ) (hh : MemLp H 2 μ)
    (hn : 0 ≤ᵐ[μ] H) (hb : 0 ≤ b) :
    value μ (H*X) ≤ b*value μ H + value μ (H*flag b X*X) := by
  have hH := hh.integrable one_le_two
  have he := (mem_flag_mul hh hx b).integrable_mul hi
  unfold value
  rw [← integral_const_mul,← integral_add (hH.const_mul _) he]
  refine integral_mono_ae (hh.integrable_mul hi) ((hH.const_mul _).add he) ?_
  filter_upwards [hn] with ω hω
  change 0 ≤ H ω at hω
  change H ω * X ω ≤ b * H ω + H ω * flag b X ω * X ω
  unfold flag
  split_ifs with h
  · rw [mul_one]
    exact le_add_of_nonneg_left (mul_nonneg hb hω)
  rw [mul_zero,zero_mul,add_zero,mul_comm b]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_of_not_gt h)) hω

theorem pairs_barrier (hm : m ≤ m₀)
    (h : μ[X | m] =ᵐ[μ] μ[X | n]) (hh : Measurable[m] H)
    (hi : MemLp X 2 μ) (hf : MemLp H 2 μ) :
    value μ (H*X) = value μ (H*μ[X | n]) := by
  have he := (condExp_mul_of_stronglyMeasurable_left hh.stronglyMeasurable
    (hf.integrable_mul hi) (hi.integrable one_le_two)).trans
      ((EventuallyEq.rfl : H =ᵐ[μ] H).mul h)
  exact (integral_condExp hm).symm.trans (integral_congr_ae he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
