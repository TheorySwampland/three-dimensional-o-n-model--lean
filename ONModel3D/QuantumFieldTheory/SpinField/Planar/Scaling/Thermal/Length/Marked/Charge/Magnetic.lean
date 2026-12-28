module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Hit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A single terminal history suffices for ordinary comparisons at
any fixed multiple of the marked radius, uniformly in temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

variable {α B : ℝ}

/-- The magnetic lower bound on the whole outer comparison box.
The same threshold applies to every row of the temperature band. -/
theorem multiple (L : ℕ) (hα : 0 < α) (hB : 0 < B) :
    ∃ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) → ∀ y ∈ box (L * 2^j),
        c * A (XY.freeState β) (2^j) ≤ twoPoint (XY.freeState β) y := by
  obtain ⟨N, c, _, hc, he⟩ := Record.Axis.restricted_multiple (3*L)
    (show 1 ≤ 1+α from le_add_of_nonneg_right hα.le) hB
  refine ⟨c, hc, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  filter_upwards [ht.eventually_ge_atTop N] with j hj β h y hy
  have ha := Active.band β
  have hh := he ha.regular hj h
  rw [Nat.mul_assoc] at hh
  exact hh.trans (ha.magnetic_order.axis_le (Charge.Cube.l1_le hy))

theorem axial (hα : 0 < α) (hB : 0 < B) :
    ∃ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) → c * A (XY.freeState β) (2^j) ≤ g β j := by
  obtain ⟨N, c, _, hc, he⟩ := Record.Axis.restricted_lower
    (show 1 ≤ 1+α from le_add_of_nonneg_right hα.le) hB
  refine ⟨c, hc, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  filter_upwards [ht.eventually_ge_atTop N] with j hj β h
  exact he (Active.band β).regular hj h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer
end
