module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green

/-! Bound the energy of a sampled window by the fourth moment of
the two tests. This uses the full smeared lattice moment, including
coincident sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision Filter
open Estimate (Pair green green_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {Y : Tests}

theorem window (h : Quad.Data ν S z μ Δ α) (hy : Good Y) (s : Spacing) :
    ∀ᶠ k in atTop, ∃ W : Plan, Samples k (shrink Y s) W ∧
      W.Inside k ((fun x : Pair => s.val • x) '' region Y) ∧
      energy ν z k W ≤ cost μ Y * (green Δ s.val)^2 := by
  have hm := total_limit (hy.shrink s)
  have ht := (tendsto_four h (shrink Y s) (shrink Y s)).div (hm.mul hm) (by norm_num)
  have hl : (fourPoint μ (shrink Y s) (shrink Y s)).re / (1 * 1) <
      cost μ Y * (green Δ s.val)^2 := by
    rw [scale h Y Y s, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, one_mul, div_one, mul_comm]
    exact mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt (lt_add_one _))
      (pow_pos (green_pos Δ s.property) _)
  filter_upwards [hm.eventually (lt_mem_nhds one_pos), ht.eventually (gt_mem_nhds hl)]
    with k hk he
  obtain ⟨W,hw⟩ := sample (hy.shrink s) hk
  refine ⟨W,hw,fun a ha hn => region_shrink Y s (hw.inside a ha hn),?_⟩
  rw [energy, avg_moment ν h.raw z hw hw]
  exact he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
