module

public import ONModel3D.StatisticalMechanics.Susceptibility.Width.Gain
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Diagonal

/-! A second one-site resampling gives the square of the diagonal lower
bound for the mixed fourth moment at distinct endpoints. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open MeasureTheory LeeYang
open ExternalField.Decay (continuous_coord)
open FixedCenter.Moderate.Site (integral_sq sphere_integrable)
open Torus (floor floor_pos)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem product (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (d : E) :
    Torus.floor N D ^ 2 ≤ mean (A.action f) (fun σ => edge A d σ ^ 2) := by
  let F (σ : V → Spin N) := edge A d σ ^ 2 * Real.exp (A.action f σ)
  have hF : Continuous F := ((continuous_edge A d).pow 2).mul (Probe.continuous_action A f).rexp
  have hi : Integrable F (prior V N) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr := (Stiffness.Mark.measurePreserving_update (V := V) (sphereLaw N)
    (A.u d)).integrable_comp_of_integrable hi
  refine (pow_two (Torus.floor N D)).le.trans
    ((mul_le_mul_of_nonneg_left (Torus.diagonal A hf (A.v d)) (Torus.floor_pos N D).le).trans ?_)
  rw [Frame.T, mean, mean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos (Probe.continuous_action A f)).le
  rw [← integral_const_mul, Stiffness.Mark.integral_resample (sphereLaw N) (A.u d) hi]
  have hc : Continuous fun σ : V → Spin N =>
      (σ (A.v d)).val A.j * (σ (A.v d)).val A.j * Real.exp (A.action f σ) :=
    ((continuous_coord _ _).mul (continuous_coord _ _)).mul (Probe.continuous_action A f).rexp
  refine integral_mono ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    hr.integral_prod_left fun σ => ?_
  rw [Torus.floor, ← integral_sq A.j, mul_assoc, ← integral_mul_const]
  have ht : Continuous fun t : Spin N => F (Function.update σ (A.u d) t) :=
    hF.comp (continuous_const.update _ continuous_id)
  refine integral_mono ((sphere_integrable (((EuclideanSpace.proj A.j).continuous.comp
    continuous_subtypeVal).pow 2)).mul_const _) (sphere_integrable ht) fun t => ?_
  dsimp only [F, edge]
  rw [Function.update_self, Function.update_of_ne (A.off d).symm, mul_pow]
  have ha : Real.exp (-(2 * |6*D| + 4)) * Real.exp (A.action f σ) ≤
      Real.exp (A.action f (Function.update σ (A.u d) t)) := by
    rw [← Real.exp_add, Real.exp_le_exp, neg_add_le_iff_le_add]
    exact Average.action_change A hf _ _ _ fun y hy => (Function.update_of_ne hy _ _).symm
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (sq_nonneg (t.val A.j)) (sq_nonneg ((σ (A.v d)).val A.j))))
  ring

theorem neighbor (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (d : E) :
    A.J d * Real.exp (-(A.J d)) * Torus.floor N D ^ 2 ≤ A.T f (A.u d) (A.v d) :=
  (mul_le_mul_of_nonneg_left (product A hf d)
    (mul_nonneg (A.ferro _) (Real.exp_pos _).le)).trans (gain A f d)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
