module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Limit
public import Mathlib.Analysis.Calculus.Deriv.Basic
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The replica mean as a continuous functional. At fixed finite
volume the overlap tilt can be expanded at any signed dose, under
the original independent-copy normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    {F X : Sample I → ℝ}

def meanCLM : C(Sample I,ℝ) →L[ℝ] ℝ :=
  (vacuum g 1 ^ 2)⁻¹ • ReflectionKernel.functional ((XY.product I).prod (XY.product I))
    ⟨weight g, continuous_weight g⟩ (ContinuousMap.id _)

theorem meanCLM_apply (f : C(Sample I,ℝ)) : meanCLM g f = mean g f := by
  change (vacuum g 1 ^ 2)⁻¹ * (∫ s, weight g s * f s ∂(XY.product I).prod (XY.product I)) = _
  rw [mean_eq,div_eq_inv_mul]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun s => mul_comm _ _))

theorem mean_integral {T : Type*} [MeasurableSpace T] {ρ : Measure T}
    {f : T → C(Sample I,ℝ)} (h : Integrable f ρ) :
    mean g (fun s => ∫ t, f t s ∂ρ) = ∫ t, mean g (f t) ∂ρ := by
  have hi := ((meanCLM g).integral_comp_comm h).symm
  simp only [meanCLM_apply] at hi
  rw [← hi]
  exact congrArg _ (funext fun s => (ContinuousMap.integral_apply h s).symm)

theorem hasSum_mean_exp (hF : Continuous F) (hX : Continuous X) :
    HasSum (fun n : ℕ => mean g (fun s => F s * X s ^ n) / n.factorial)
      (mean g fun s => F s * Real.exp (X s)) := by
  let f : C(Sample I,ℝ) := ⟨F,hF⟩
  let x : C(Sample I,ℝ) := ⟨X,hX⟩
  have h := (meanCLM g).hasSum ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).mul_left f)
  simp only [mul_smul_comm,map_smul,smul_eq_mul,meanCLM_apply] at h
  have he : (⇑(f * NormedSpace.exp x)) = fun s => F s * Real.exp (X s) := by
    funext s
    rw [ContinuousMap.mul_apply,Laplace.exp_apply]
    rfl
  rw [he] at h
  refine h.congr_fun fun n => ?_
  rw [div_eq_inv_mul]
  congr 2

theorem hasDerivAt_mean_exp (hF : Continuous F) (hX : Continuous X) (t : ℝ) :
    HasDerivAt (fun r => mean g (fun s => F s * Real.exp (r * X s)))
      (mean g fun s => X s * (F s * Real.exp (t * X s))) t := by
  let f : C(Sample I,ℝ) := ⟨F,hF⟩
  let x : C(Sample I,ℝ) := ⟨X,hX⟩
  have h := (meanCLM g).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const' x t).const_mul f)
  have he (r : ℝ) : meanCLM g (f * NormedSpace.exp (r • x)) =
      mean g (fun s => F s * Real.exp (r * X s)) := by
    rw [meanCLM_apply]
    refine congrArg _ (funext fun s => ?_)
    rw [ContinuousMap.mul_apply,Laplace.exp_smul_apply]
    rfl
  have hd : meanCLM g (f * (x * NormedSpace.exp (t • x))) =
      mean g (fun s => X s * (F s * Real.exp (t * X s))) := by
    rw [meanCLM_apply]
    refine congrArg _ (funext fun s => ?_)
    rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,Laplace.exp_smul_apply,mul_left_comm]
    rfl
  simpa only [Function.comp_def,he,hd] using h

omit [Fintype E] in
theorem tilt_add (v w : I → ℝ) (s : Sample I) :
    tilt (v+w) s = tilt v s * tilt w s := by
  simp only [tilt,Pi.add_apply,add_mul,Finset.sum_add_distrib,Real.exp_add]

theorem hasSum_mean_tilt (hF : Continuous F) (v : I → ℝ) :
    HasSum (fun n : ℕ => mean g (fun s => F s * (∑ i, v i * overlap s i)^n) / n.factorial)
      (mean g fun s => F s * tilt v s) :=
  hasSum_mean_exp g hF (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_overlap i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
