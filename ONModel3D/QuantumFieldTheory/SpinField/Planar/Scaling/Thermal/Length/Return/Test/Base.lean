module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base

/-! The initial dose fits the probe band for every active free state.
The budget can be enlarged to pay the two endpoint transfer times
without changing the common capacity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision
open Collision.Ring (Stack)
open Collision.Projection (base base_profile_at base_safe band)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {C M : ℝ} {W : Peak.Windows} {R δ t : ℝ}

theorem base_fits_at {Q : BudgetAt ν z Γ} (hδ : 0 < δ) (hr : 10 ≤ R)
    (hc : Γ.rate W.r ≤ Q.C) (hQ : 1 ≤ Q.T) (ht : Q.M * |t| ≤ 1/16) :
    FitsAt Q (band W R hδ) (base W t) := by
  refine (FitsAt.empty Q _).push (base_profile_at W Q.large hc) (base_safe hδ hr)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ht ?_
  rw [Stack.empty_total, add_zero]
  exact ht.trans ((by norm_num : (1:ℝ)/16 ≤ 1).trans hQ)

theorem large_budget_at (h : Control ν z Γ)
    (hM : Return.Odd.CapacityAt ν z Γ C M) (hC : 256 ≤ C) (T : ℝ) :
    ∃ Q : BudgetAt ν z Γ, Q.C = C ∧ Q.M = M ∧ Q.T = 1 + M * |T| + M * |T| := by
  have hm := mul_nonneg hM.1.le (abs_nonneg T)
  exact Flow.budget_at h hC hM (add_nonneg (add_nonneg zero_le_one hm) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
