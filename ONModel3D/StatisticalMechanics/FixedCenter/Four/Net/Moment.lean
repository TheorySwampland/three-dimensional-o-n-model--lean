module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Net.Conditional

/-! The reduced observables are integrable because the absolute net
current is bounded by the full edge multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net

open Five.Angular (Flow)
open Arrow (total net moment moment_total moment_total_sq moment_exp_total moment_const)
open Bessel (psi psi_nonneg)

variable {V E : Type} {k : E} {J : E → ℝ}

theorem order_le_total (m : Flow E) (k : E) : ((net m k).natAbs : ℝ) ≤ total m k := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact Arrow.abs_net_le_total m k

theorem psi_le_count (hk : 0 < J k) (m : Flow E) :
    psi (J k) (net m k).natAbs ≤ (total m k : ℝ) + J k :=
  (Bessel.psi_le_add hk _).trans (add_le_add (order_le_total m k) le_rfl)

variable [Fintype V] [Fintype E] [DecidableEq V] (u v : E → V)
  (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hk : 0 < J k)

include hJ hk

theorem moment_psi :
    moment u v J t (fun m => psi (J k) (net m k).natAbs) := by
  refine ((moment_total u v hJ t k).add (moment_const u v hJ t (J k))).mono fun m => ?_
  rw [abs_of_nonneg (psi_nonneg hk _), abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hk.le)]
  exact psi_le_count hk m

theorem moment_psi_sq :
    moment u v J t (fun m => psi (J k) (net m k).natAbs ^ 2) := by
  have h := ((moment_total_sq u v hJ t k).add (moment_const u v hJ t ((J k) ^ 2))).const_mul 2
  refine h.mono fun m => ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (psi_nonneg hk _) (psi_le_count hk m) 2).trans ?_
  nlinarith only [sq_nonneg ((total m k : ℝ) - J k)]

omit hk in
theorem moment_exp_net (k : E) {w : ℝ} (hw : 0 ≤ w) (a : ℝ) :
    moment u v J t (fun m => Real.exp (w * (net m k).natAbs + a)) := by
  refine ((moment_exp_total u v hJ t k w).mul_const (Real.exp a)).mono fun m => ?_
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    ← Real.exp_add, Real.exp_le_exp]
  exact add_le_add (mul_le_mul_of_nonneg_left (order_le_total m k) hw) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net
end
