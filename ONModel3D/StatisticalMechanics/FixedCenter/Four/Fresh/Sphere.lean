module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Boundary
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Bound
import Mathlib.Tactic

/-! A Haar spin projected on the complement of the first plane is
uniform in the transverse unit ball. The planar modulus is then
the square root of the remaining squared length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

open QuantumFieldTheory.SpinField.Critical.Charge
open Set Metric

variable {N : ℕ+} {a b c d : Fin N}

theorem integrable_disc (a b : Fin N) [Nonempty (Residual a b)] :
    Integrable (fun z => Real.log (discRadius z) ^ 4) (discLaw a b) := by
  have hi : IntegrableOn (fun x : Transverse a b => radial ‖x‖) (ball 0 1) volume :=
    (integrableOn_fun_norm_addHaar _).mpr (integrable_radial _)
  have he : (closedBall (0 : Transverse a b) 1) =ᵐ[volume] ball 0 1 := by
    refine ae_eq_set.mpr ⟨?_,?_⟩
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero
    rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  have hj : IntegrableOn (fun x : Transverse a b => radial ‖x‖) (closedBall 0 1) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set he]
    exact hi
  have hz := (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp hj
  exact hz.smul_measure (ENNReal.inv_ne_top.mpr (measure_closedBall_pos volume _ one_pos).ne')

theorem integrable_coord (hd : Moderate.Coupling.Distinct a b c d) :
    Integrable (fun z => Real.log ‖coord a b z‖ ^ 4) (sphereLaw N) := by
  have : Nonempty (Residual a b) := ⟨⟨c,hd.ac.symm,hd.bc.symm⟩⟩
  have h := (spinProj_preserving hd.ab).integrable_comp_of_integrable (integrable_disc a b)
  have he (s : Spin N) : discRadius (spinProj a b s) = ‖coord a b s‖ := by
    rw [← sq_eq_sq₀ (discRadius_nonneg _) (norm_nonneg _), discRadius_sq, norm_coord_sq hd.ab]
  simpa only [Function.comp_def, he] using h

/-- A single finite constant independent of the chosen axes. -/
def sphereCost (N : ℕ+) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, ∫ z, Real.log ‖coord a b z‖ ^ 4 ∂sphereLaw N

theorem sphereCost_nonneg (N : ℕ+) : 0 ≤ sphereCost N :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem coord_le (a b : Fin N) :
    (∫ z, Real.log ‖coord a b z‖ ^ 4 ∂sphereLaw N) ≤ sphereCost N := by
  refine le_trans ?_ (single_le_sum (f := fun i : Fin N =>
    ∑ j : Fin N, ∫ z, Real.log ‖coord i j z‖ ^ 4 ∂sphereLaw N)
    (fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) (mem_univ a))
  exact single_le_sum (f := fun j : Fin N =>
    ∫ z, Real.log ‖coord a j z‖ ^ 4 ∂sphereLaw N)
    (fun _ _ => integral_nonneg fun _ => by positivity) (mem_univ b)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
