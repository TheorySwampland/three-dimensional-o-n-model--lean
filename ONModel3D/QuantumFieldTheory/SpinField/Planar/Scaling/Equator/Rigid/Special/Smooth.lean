module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry

/-! Moving the smoothing of the stress to the marked spins.
The strain field stays in place, so no derivative is lost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation renaming shift → move, translate → moveSpin
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw moment moment_integrable)
open Selection.Observation.Estimate.Discrete.Change (smooth smooth_apply)
open Selection.Observation.Estimate.Ward

variable {ν : Mesh.Grid.Law} {n r : ℕ} {D : ℝ} {U : Raw}

theorem moment_shift (hν : IsFreeBoundaryState betaChi ν) (l : Fin n → Fin 2)
    (x : Fin n → Site) (X : Observable) (s y : Site) :
    moment ν l x (move s X) y = moment ν l (x + fun _ => -s) X y := by
  let F (σ : SpinConfiguration 2) :=
    move y X σ * ∏ j, (σ (x j + -s)).val (l j)
  refine Eq.trans ?_ ((Posterior.shift_preserving hν s).integral_comp' F)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change move y (move s X) σ * _ = F (moveSpin s σ)
  have he : moveSpin s (moveSpin y σ) = moveSpin y (moveSpin s σ) := by
    funext z
    simp only [moveSpin]
    congr 1
    abel
  unfold F
  simp only [move,Function.comp_apply,he]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [moveSpin]

private theorem contraction_smooth (q : ℕ) (U : Raw) (A : Stress.Tensor) (σ : SpinConfiguration 2) :
    contraction A (smooth q U σ) =
      ((box q).card : ℝ)⁻¹ * ∑ s ∈ box q, contraction A (U (moveSpin s σ)) := by
  simp only [contraction,smooth_apply]
  rw [Finset.sum_comm (f := fun s i => ∑ j, A i j * U (moveSpin s σ) i j)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem smooth_pull (hν : IsFreeBoundaryState betaChi ν) (hU : Mesh.Local ν U r D)
    (l : Fin n → Fin 2) (x : Fin n → Site) (q : ℕ) (A : Stress.Tensor) (y : Site) :
    moment ν l x (fun σ => contraction A (smooth q U σ)) y =
      ((box q).card : ℝ)⁻¹ * ∑ s ∈ box q,
        moment ν l (x + fun _ => -s) (fun σ => contraction A (U σ)) y := by
  let X (σ : SpinConfiguration 2) := contraction A (U σ)
  have hX : Integrable X ν.toMeasure := by
    unfold X contraction
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hU.state i j).1.integrable (by norm_num)).const_mul _
  have hi (s : Site) : Integrable (move s X) ν.toMeasure :=
    ((Threshold.reflected hν).1.stationary s).integrable_comp_of_integrable hX
  simp_rw [← moment_shift hν]
  unfold moment
  simp only [move,Function.comp_apply,contraction_smooth,Finset.sum_mul,mul_assoc,
    integral_const_mul]
  exact congrArg (((box q).card : ℝ)⁻¹ * ·) (integral_finsetSum (box q)
    fun s _ => moment_integrable l x hν (hi s) y)

theorem reading_smooth (hν : IsFreeBoundaryState betaChi ν) (hU : Mesh.Local ν U r D)
    (a : Spacing) (l : Fin n → Fin 2) (x : Fin n → Site) (q M : ℕ)
    (A : Discrete.Common.Stokes.Potential) :
    Stream.reading ν a (smooth q U) l x M A =
      ((box q).card : ℝ)⁻¹ * ∑ s ∈ box q, Stream.reading ν a U l (x + fun _ => -s) M A := by
  simp only [Stream.reading,smooth_pull hν hU,← Finset.mul_sum]
  rw [Finset.sum_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
