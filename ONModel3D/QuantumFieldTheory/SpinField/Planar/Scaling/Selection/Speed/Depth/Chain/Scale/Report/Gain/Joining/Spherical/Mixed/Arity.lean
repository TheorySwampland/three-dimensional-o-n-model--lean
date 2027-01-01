module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Maximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use an arbitrarily small positive exponential margin to pay
for the choice of split level. The remaining constant is per
original item, independent of its chain length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Real (exp)
variable {η : ℝ}

theorem arity_one (hη : 0 < η) (n : ℕ) :
    1 + 2*(n:ℝ) ≤ (1+2/η)*exp (η*n) := by
  rw [add_mul,one_mul]
  refine add_le_add (Real.one_le_exp (mul_nonneg hη.le (Nat.cast_nonneg _))) ?_
  have he := Real.add_one_le_exp (η*n)
  have hu : 2*(n:ℝ) = 2/η*(η*n) := by field_simp
  rw [hu]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)

theorem arity (hη : 0 < η) (w : Family) :
    (∏ i, (1+2*((w.2 i).marks:ℝ))) ≤ (1+2/η)^w.1 * exp (η*count w.2) := by
  refine (prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => arity_one hη (w.2 i).marks)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
    count,Nat.cast_sum,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
