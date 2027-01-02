module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spend a logarithmic window to remove the measured signed tail to arbitrary order, uniformly in the input direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ}
    {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {a : E} {ρ D : ℝ}

theorem truncate (hw : PositiveScale l w) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    {X : Type*} [NormedAddCommGroup X] (n : ℕ)
    {F : ℕ → X → ℤ → E} {A : ℕ → X → E} (hs : ∀ s x, HasSum (F s x) (A s x))
    (hf : ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ x j, ‖F s x j‖ ≤ D * ρ^j.natAbs * ‖x‖^n)
    (M : ℕ) :
    ∀ᶠ b in atTop, ∀ᶠ s in l, ∀ x,
      ‖A s x - ∑ j ∈ Icc (-(depth w b s:ℤ)) (depth w b s:ℤ), F s x j‖ ≤
        w s^M * ‖x‖^n := by
  obtain ⟨C,hC,h⟩ := hf
  have ht : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ.2)
  have hp := Real.sqrt_pos.mpr hρ.1
  have hc := neg_pos.mpr (Real.log_neg hp ht)
  filter_upwards [hw.decay hc (lower_depth w) (M+1)] with b hb
  have ha := Relay.Era.Window.absorb hw (hb.const_mul_left (C * mass ρ))
  filter_upwards [ha,h] with s hs' he x
  have hm := mass_nonneg ρ
  rw [Real.norm_of_nonneg (by positivity),neg_neg,mul_comm (Real.log _),
    Real.exp_natCast_mul,Real.exp_log hp] at hs'
  have hx (j : ℤ) : ‖F s x j‖ ≤ C * ‖x‖^n * ρ^j.natAbs :=
    (he x j).trans_eq (by ring)
  refine (signed_bound hρ (by positivity) (hs s x) hx (depth w b s)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ ‖x‖^n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
