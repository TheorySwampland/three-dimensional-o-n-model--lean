module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellSource
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellEnergy
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GreenVariational

/-! The subgaussian operator on a dyadic cube. A zero block average allows
subtraction of the block mean of the test. The scalar Green form is
controlled directly by its potential energies, as in longitudinal-zero/block.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram

variable {n j : ℕ}

theorem cell_source_energy_le (h : j ≤ n) (g : Infrared.Source 1) :
    ‖(1 - cellProjection n j) (cellVector n (fun a => g a 0))‖^2 ≤
      3 * ((2:ℝ)^(n-j))^2 * Infrared.cost g := by
  refine (cell_energy_le h _).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (sum_gradient_le_cost (site_injective n) g)) (by positivity))
  refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 1))

theorem pair_cell_residual (x : EuclideanSpace ℝ (Cell n)) (j : ℕ) (g : Infrared.Source 1) :
    Infrared.pair (cellSource n ((1 - cellProjection n j) x)) g =
      ⟪x,(1 - cellProjection n j) (cellVector n (fun a => g a 0))⟫_ℝ := by
  rw [← (isProjection_cellProjection n j).one_sub.symm, pair_cellSource,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,dotProduct,cellVector_apply,mul_comm]

private theorem linear_minus_energy_le {a b c e : ℝ} (hc : 0 < c) (hb : b^2 ≤ c*e) :
    2*(a*b) - e ≤ c*a^2 := by
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith only [sq_nonneg (c*a - b),hb]

theorem greenForm_cell_residual_le (h : j ≤ n) (x : EuclideanSpace ℝ (Cell n)) :
    Infrared.greenForm (cellSource n ((1 - cellProjection n j) x)) ≤
      3 * ((2:ℝ)^(n-j))^2 * ‖x‖^2 := by
  refine greenForm_le_of_pair fun g => ?_
  rw [pair_cell_residual]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left
    (real_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans ?_
  exact linear_minus_energy_le (by positivity) (cell_source_energy_le h g)

theorem residual_green_le {K : EuclideanSpace ℝ (Cell n) →ₗ[ℝ] EuclideanSpace ℝ (Cell n)}
    {D : ℝ} (hD : 0 ≤ D) (hk : ∀ v, ⟪v,K v⟫_ℝ =
      D / ((2:ℝ)^n)^2 * Infrared.greenForm (cellSource n v))
    (j : ℕ) (h : j ≤ n) (x : EuclideanSpace ℝ (Cell n)) :
    ⟪x,residual K (cellProjection n j) x⟫_ℝ ≤
      3 * D / (2:ℝ)^(2*j) * ‖x‖^2 := by
  rw [residual,LinearMap.comp_apply,← (isProjection_cellProjection n j).one_sub.symm,
    LinearMap.comp_apply,hk]
  refine (mul_le_mul_of_nonneg_left (greenForm_cell_residual_le h x) (by positivity)).trans_eq ?_
  rw [pow_sub₀ _ (by norm_num) h,mul_comm 2 j,pow_mul]
  field_simp

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
