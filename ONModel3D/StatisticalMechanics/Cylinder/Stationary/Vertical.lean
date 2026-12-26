module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Source
import Mathlib.Tactic

/-! Equal endpoint shifts cancel, while the difference gives a linear tilt with the Gaussian normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N L : ℕ+} {β : ℝ}

theorem reading_sub (u v : Source N L) (s : Layer N L) :
    reading (v - u) s = reading v s - reading u s := by
  simp only [reading, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem shifted_gram (u v : Source N L) (s t : Layer N L) :
    ∑ q, shifted u q s * shifted v q t =
      (∑ x, ⟪(s x).val, (t x).val⟫_ℝ) + reading v s + reading u t +
        (price u + price v - price (v - u)) := by
  have hv : (∑ q : Square L × Fin N, (s q.1).val q.2 * (t q.1).val q.2) =
      ∑ x, ⟪(s x).val, (t x).val⟫_ℝ := by
    simp only [Fintype.sum_prod_type, PiLp.inner_apply, Real.inner_apply]
  rw [← hv]
  simp only [reading, price, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [shifted, ContinuousMap.coe_mk, Pi.sub_apply]
  ring

theorem vertical_shift (β : ℝ) (u v : Source N L) (s t : Layer N L) :
    side β u s * side β v t * Real.exp (β * ∑ q, shifted u q s * shifted v q t) =
      Vacuum.lead N L β * (P N L β 1 s t *
        Real.exp (β * (reading (v - u) s - reading (v - u) t - price (v - u)))) := by
  have hi : Real.exp (β * (horizontal s / 2 - reading u s - price u)) *
      Real.exp (β * (horizontal t / 2 - reading v t - price v)) *
      Real.exp (β * ∑ q, shifted u q s * shifted v q t) =
      kernel β s t * Real.exp (β * (reading (v - u) s - reading (v - u) t - price (v - u))) := by
    rw [shifted_gram, reading_sub, reading_sub, kernel, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    ring
  simp only [side, ContinuousMap.coe_mk]
  rw [div_mul_div_comm, div_mul_eq_mul_div, hi, ← P_one]
  have := wave_pos β s
  have := wave_pos β t
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
