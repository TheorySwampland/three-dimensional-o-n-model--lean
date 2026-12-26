module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Statistic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! The ordinary angular graph is the sourceless XY current law. A
single count is therefore bounded in expectation by the edge strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

def edge (u v : E → V) (e : E) : XY.Charge V :=
  XY.evaluation (u e) / XY.evaluation (v e)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem character_eq (u v : E → V) :
    Five.Angular.character u v = XY.Current.direction (edge u v) := by
  funext a
  rcases a with ⟨e, rfl | rfl⟩
  · simp [Five.Angular.character, Five.Angular.tip, XY.Current.direction, edge, inv_div]
  · rfl

omit [Fintype V] [DecidableEq V] in
theorem atom_zero (u v : E → V) (J : E → ℝ) :
    atom u v J 0 = XY.Current.sector (XY.Current.direction (edge u v)) (XY.Current.rate J) 1 := by
  have he : Five.Angular.rate J 0 = XY.Current.rate J := by
    ext a
    simp [Five.Angular.rate, Five.Angular.bias, XY.Current.rate]
  funext m
  rw [atom, he, character_eq]

omit [DecidableEq V] in
theorem Z_zero (u v : E → V) (J : E → ℝ) :
    Z u v J 0 1 = XY.partition (edge u v) J 1 :=
  (hasSum_atom u v J 0).unique (by rw [atom_zero]; exact XY.Current.hasSum_partition _ _)

theorem law_zero (u v : E → V) (J : E → ℝ) :
    law u v J 0 = XY.Current.mass (edge u v) J 1 := by
  funext m
  rw [law_eq, Z_zero, atom_zero]
  rfl

theorem avg_arrow_zero_le (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (a : E × Bool) :
    avg u v J 0 (fun m => m a) ≤ J a.1 / 2 := by
  classical
  have he := XY.Current.hasSum_count (edge u v) J 1 a
  rw [avg, law_zero]
  simp_rw [mul_comm (XY.Current.mass _ _ _ _)]
  rw [he.tsum_eq]
  exact mul_le_of_le_one_right (div_nonneg (hJ _) zero_le_two) (XY.Current.fourier_le_one _ _ _)

theorem mean_zero_le (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (e : E) :
    mean u v J 0 e ≤ J e := by
  have h := avg_add (moment_arrow u v hJ 0 (e,true)) (moment_arrow u v hJ 0 (e,false))
  simp only [mean, total, XY.Current.count, Nat.cast_add]
  rw [h]
  exact (add_le_add (avg_arrow_zero_le u v hJ (e,true)) (avg_arrow_zero_le u v hJ (e,false))).trans_eq
    (add_halves _)

theorem avg_exp_load_zero_le (u v : E → V) (hJ : ∀ e, 0 ≤ J e)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    avg u v J 0 (fun m => Real.exp (load r m)) ≤
      Real.exp (∑ e, J e * (Real.exp (r e) - 1)) := by
  rw [avg, law_zero]
  simp_rw [mul_comm (XY.Current.mass _ _ _ _)]
  exact XY.Current.exponential_bound (edge u v) hJ hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
