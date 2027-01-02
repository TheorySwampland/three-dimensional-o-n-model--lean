module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pressure increment of paired layers. Reflection at a layer boundary makes these increments monotone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess

open Filter Finset
open scoped Topology

/-- The logarithm of the partition function on a strip of `2*n` layers. -/
structure Strip (a : ℕ → ℝ) : Prop where
  empty : a 0 = 0
  convex : ∀ n, 2*a (n+1) ≤ a n + a (n+2)
  upper : ∃ C, ∀ n, a n ≤ n*C

def pressure (a : ℕ → ℝ) := ⨆ n, a (n+1) - a n

variable {a : ℕ → ℝ} (h : Strip a)

include h

theorem Strip.increasing : Monotone (fun n => a (n+1) - a n) := by
  apply monotone_nat_of_le_succ
  intro n
  change a (n+1) - a n ≤ a (n+2) - a (n+1)
  linarith only [h.convex n]

theorem Strip.bounded : BddAbove (Set.range (fun n => a (n+1) - a n)) := by
  obtain ⟨C,hC⟩ := h.upper
  refine ⟨C,?_⟩
  rintro _ ⟨n,rfl⟩
  change a (n+1) - a n ≤ C
  by_contra! ht
  have hp : 0 < a (n+1) - a n - C := sub_pos.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt ((n*C - a n) / (a (n+1) - a n - C))
  have hl : k * (a (n+1) - a n) ≤ a (n+k) - a n := by
    calc
      _ = ∑ _i ∈ range k, (a (n+1) - a n) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ ∑ i ∈ range k, (a (n+(i+1)) - a (n+i)) := by
        exact sum_le_sum fun i _ => h.increasing (Nat.le_add_right n i)
      _ = _ := sum_range_sub (fun i => a (n+i)) k
  have hu := hC (n+k)
  rw [Nat.cast_add] at hu
  linarith only [(div_lt_iff₀ hp).mp hk,hl,hu]

theorem Strip.increment :
    Tendsto (fun n => a (n+1) - a n) atTop (𝓝 (pressure a)) :=
  tendsto_atTop_ciSup h.increasing h.bounded

theorem Strip.average :
    Tendsto (fun n => a n / n) atTop (𝓝 (pressure a)) := by
  refine h.increment.cesaro.congr fun n => ?_
  simp only [sum_range_sub,h.empty,sub_zero,div_eq_mul_inv,mul_comm]

theorem Strip.at_most (n : ℕ) : a n ≤ n * pressure a := by
  calc
    a n = ∑ i ∈ range n, (a (i+1) - a i) := by rw [sum_range_sub,h.empty,sub_zero]
    _ ≤ ∑ _i ∈ range n, pressure a := sum_le_sum fun i _ => le_ciSup h.bounded i
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess
end
