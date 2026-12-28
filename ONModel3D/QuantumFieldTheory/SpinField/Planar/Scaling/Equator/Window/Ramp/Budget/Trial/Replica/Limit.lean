module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Average
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp

/-! The integer replica moment limit for a single white tag.
The order of the moment is fixed before the number of copies grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

def amplitude (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹

theorem amplitude_zero : Tendsto amplitude atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem amplitude_sq (n : ℕ) : (amplitude n)^2 = (n : ℝ)⁻¹ := by
  rw [amplitude,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem amplitude_mem (n : ℕ) : amplitude n ∈ Set.Icc (0:ℝ) 1 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [amplitude]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)⟩

/-- One factor after integrating out all copies of one white tag. -/
def packet (v : Fin k → Channel.Vector) (n : ℕ) := response v (amplitude n) ^ n

theorem packet_tendsto (v : Fin k → Channel.Vector) :
    Tendsto (packet v) atTop (𝓝 (Real.exp (second v))) := by
  obtain ⟨F,hF,h⟩ := average_expansion (k := k)
  let g := fun n : ℕ => second v + amplitude n * F (v,amplitude n)
  have hg : Tendsto g atTop (𝓝 (second v)) := by
    have hx := hF.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := v)).prodMk_nhds amplitude_zero)
    simpa only [zero_mul,add_zero,g,Function.comp_apply] using
      (amplitude_zero.mul hx).const_add (second v)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ)⁻¹ * g n)) atTop (𝓝 (second v)) := by
    refine hg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_inv_cancel_left₀ (Nat.cast_pos.mpr hn).ne' _).symm
  refine (Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => (n : ℝ)⁻¹ * g n) hlim).congr fun n => ?_
  rw [packet,h,amplitude_sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
