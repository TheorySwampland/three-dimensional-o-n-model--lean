module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Budget
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Drag
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Direct
import Mathlib.Tactic

/-! Lower bounds independent of volume and period, for the magnetization
and the diagonal of the two-leg kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β h : ℝ}

def coef (β : ℝ) := Real.exp (-(budget β)) / 8

theorem coef_pos (β : ℝ) : 0 < coef β := by
  unfold coef
  positivity

theorem magnetic (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h) (hu : h ≤ 1)
    {x : T → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (i : T) :
    coef β * h * x i ^ 2 ≤ m (interaction β p) (fun _ => h) x i := by
  refine le_trans ?_ (first_lower (data hβ p hh hu) hx hx' i)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 8)) hh.le) (sq_nonneg _)

theorem diagonal (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h) (hu : h ≤ 1)
    {x : T → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (i : T) :
    coef β * h ^ 2 * x i ^ 4 ≤ M (interaction β p) (fun _ => h) x i i :=
  entry_lower (data hβ p hh hu) hx hx' i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
