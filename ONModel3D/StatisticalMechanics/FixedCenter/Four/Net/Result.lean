module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Net.Mean

/-! Exponential estimates for the full multiplicity at a fixed edge.
Neither the strengths elsewhere nor the imaginary angles enter the
negative exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net

open Five.Angular (Flow)
open Arrow (total net avg moment_exp_total moment_const avg_const)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (u v : E → V)
  {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) {k : E} (hk : 0 < J k)

include hJ hk

theorem exp_le {w : ℝ} (hw : 0 ≤ w) :
    avg u v J t (fun m => Real.exp (w * total m k)) ≤
      avg u v J t (fun m => Real.exp (w * (net m k).natAbs + J k * (Real.exp w - 1))) := by
  classical
  refine avg_le hJ hk (moment_exp_total u v hJ t k w)
    (moment_exp_net u v hJ t k hw _) fun m => ?_
  rw [block_exp, block_fixed _ (fixed_net k (fun a =>
    Real.exp (w * a.natAbs + J k * (Real.exp w - 1))))]
  exact Bessel.I_up hk hw (order m)

theorem exp_neg_le :
    avg u v J t (fun m => Real.exp (-(total m k : ℝ))) ≤
      Real.exp (1 - (1 - 1 / Real.exp 1) * J k) := by
  classical
  let C := Real.exp (1 - (1 - 1 / Real.exp 1) * J k)
  have he : (fun m : Flow E => Real.exp (-(total m k : ℝ))) =
      fun m => Real.exp (-1 * total m k) := funext fun _ => by rw [neg_one_mul]
  change _ ≤ C
  rw [he, ← avg_const u v hJ t C]
  refine avg_le hJ hk (moment_exp_total u v hJ t k (-1))
    (moment_const u v hJ t C) fun m => ?_
  rw [block_exp, block_fixed _ (fixed_const k C), Real.exp_neg, ← div_eq_mul_inv]
  exact Bessel.I_down hk (order m)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net
end
