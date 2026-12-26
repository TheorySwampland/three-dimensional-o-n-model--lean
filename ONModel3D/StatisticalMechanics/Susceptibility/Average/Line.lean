module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Response

/-! The total field reading along a linear change of the radius at one vertex.
Its derivative includes the explicit contribution of the moving field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open LeeYang
open LayerBridge.Capacity (covariance_add covariance_scale)

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

/-- Couplings touching the selected site, including the full strength of
each parallel edge. -/
def near (x : V) (e : E) : ℝ := if R.u e = x ∨ R.v e = x then R.J e else 0

omit [Fintype V] [Fintype E] in
theorem near_nonneg (x : V) (e : E) : 0 ≤ R.near x e :=
  ite_nonneg (R.ferro e) le_rfl

def mark (x : V) (σ : V → Spin 2) : ℝ := R.f x * X x σ

def slope (x : V) (σ : V → Spin 2) : ℝ :=
  (∑ e, R.near x e * bond (R.u e) (R.v e) σ) + R.mark x σ

def line (x : V) (s : ℝ) (σ : V → Spin 2) : ℝ := R.spin σ + s * R.slope x σ

def signal (x : V) (s : ℝ) (σ : V → Spin 2) : ℝ := R.probe σ + s * R.mark x σ

def amount (x : V) (s : ℝ) : ℝ :=
  mean (R.line x s) R.probe + s * mean (R.line x s) (R.mark x)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem continuous_mark (x : V) : Continuous (R.mark x) :=
  continuous_const.mul (continuous_X x)

omit [Fintype V] in
theorem continuous_slope (x : V) : Continuous (R.slope x) :=
  (continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_bond (R.u e) (R.v e))).add
    (R.continuous_mark x)

theorem continuous_line (x : V) (s : ℝ) : Continuous (R.line x s) :=
  R.continuous_spin.add (continuous_const.mul (R.continuous_slope x))

theorem amount_eq (x : V) (s : ℝ) :
    R.amount x s = mean (R.line x s) (R.signal x s) := by
  have hc : Continuous fun σ => s * R.mark x σ := (R.continuous_mark x).const_mul _
  unfold signal
  rw [LayerBridge.Capacity.mean_add _ R.continuous_probe hc (R.continuous_line x s),
    LayerBridge.Capacity.mean_const_mul]
  rfl

theorem amount_deriv (x : V) (s : ℝ) :
    HasDerivAt (R.amount x)
      (mean (R.line x s) (R.mark x) + covariance (R.line x s) (R.signal x s) (R.slope x)) s := by
  have h1 := mean_deriv R.continuous_spin R.continuous_probe (R.continuous_slope x) s
  have h2 := mean_deriv R.continuous_spin (R.continuous_mark x) (R.continuous_slope x) s
  refine (h1.fun_add ((hasDerivAt_id' s).fun_mul h2)).congr_deriv ?_
  have hc : Continuous fun σ => s * R.mark x σ := (R.continuous_mark x).const_mul _
  unfold signal
  rw [covariance_comm _ (fun σ => _ + s * R.mark x σ),
    covariance_add (R.continuous_line x s) (R.continuous_slope x) R.continuous_probe hc,
    covariance_scale, covariance_comm _ (R.slope x) R.probe,
    covariance_comm _ (R.slope x) (R.mark x)]
  unfold line
  ring

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
