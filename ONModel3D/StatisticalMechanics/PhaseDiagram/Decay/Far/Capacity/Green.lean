module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Riemann
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-! Green's identity: the energy of a function of class `C ^ 2` with compact support is its
pairing with its Laplacian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian divField contDiff_slope)
open scoped InnerProductSpace

variable {ψ : Space → ℝ}

theorem norm_fderiv_sq (ψ : Space → ℝ) (x : Space) :
    ‖fderiv ℝ ψ x‖ ^ 2 = ∑ i, Newton.slope ψ i x ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ ψ x)
  have h1 : ‖fderiv ℝ ψ x‖ = ‖v‖ := ((InnerProductSpace.toDual ℝ Space).symm.norm_map _).symm
  have h2 (i : Fin 3) : Newton.slope ψ i x = v i := by
    have h3 : fderiv ℝ ψ x (Newton.axis i) = ⟪v, Newton.axis i⟫_ℝ := by
      simp only [v, InnerProductSpace.toDual_symm_apply]
    rw [Newton.slope, h3, Newton.axis, EuclideanSpace.inner_single_right]
    simp
  rw [h1, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [h2]

/-- Green's identity. -/
theorem integral_laplacian_mul (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, laplacian ψ x * ψ x = -∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
  have hs (i : Fin 3) : ContDiff ℝ 1 (Newton.slope ψ i) := contDiff_slope hψ i
  have hss (i : Fin 3) : Continuous (Newton.slope (Newton.slope ψ i) i) :=
    ((hs i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 (i : Fin 3) : Integrable fun x => ψ x * Newton.slope (Newton.slope ψ i) i x :=
    (hψ.continuous.mul (hss i)).integrable_of_hasCompactSupport hc.mul_right
  have hcs (i : Fin 3) : HasCompactSupport (Newton.slope ψ i) := by
    refine .of_support_subset_isCompact hc fun x hx => ?_
    by_contra h1
    refine hx ?_
    have h2 : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => h1 (tsupport_fderiv_subset ℝ h3)
    rw [Newton.slope, h2]
    rfl
  have c2 (i : Fin 3) : Integrable fun x => Newton.slope ψ i x * Newton.slope ψ i x :=
    ((hs i).continuous.mul (hs i).continuous).integrable_of_hasCompactSupport (hcs i).mul_right
  have c3 (i : Fin 3) : Integrable fun x => ψ x * Newton.slope ψ i x :=
    (hψ.continuous.mul (hs i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have key (i : Fin 3) : ∫ x, ψ x * Newton.slope (Newton.slope ψ i) i x = -∫ x, Newton.slope ψ i x * Newton.slope ψ i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := Newton.axis i)
      (f := ψ) (g := Newton.slope ψ i) (c2 i) (c1 i) (c3 i)
      (fun x _ => hψ.differentiable two_ne_zero x) fun x _ => (hs i).differentiable one_ne_zero x
  have e1 (x : Space) : laplacian ψ x * ψ x = ∑ i, ψ x * Newton.slope (Newton.slope ψ i) i x := by
    rw [laplacian, divField, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 (x : Space) : ‖fderiv ℝ ψ x‖ ^ 2 = ∑ i, Newton.slope ψ i x * Newton.slope ψ i x := by
    rw [norm_fderiv_sq]
    exact Finset.sum_congr rfl fun i _ => sq _
  simp only [e1, e2]
  rw [integral_finsetSum _ fun i _ => c1 i, integral_finsetSum _ fun i _ => c2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
