module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactEnergy
public import NonzeroQFT.EuclideanPullback

/-! Real logarithmic time acts on a Schwartz test through both its argument
and the volume of the sampling cell. The generator commutes with any
invertible linear change of spatial coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical QFTInfra.Foundation Filter LineDeriv
open Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (coord coord_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv rotationRealTestCLM)
open scoped Topology

/-- The logarithmic derivative of the unnormalized Riemann sum. -/
def generator : RealTest →L[ℝ] RealTest :=
  (-3 : ℝ) • ContinuousLinearMap.id ℝ RealTest -
    ∑ i : Fin 3, (coord i).comp (axisDerivative i)

theorem generator_apply (f : RealTest) (x : Point 2) :
    generator f x = -3 * f x - fderiv ℝ f x x := by
  simp only [generator, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply,
    sum_apply, ContinuousLinearMap.comp_apply, coord_apply]
  have hv : ∑ i, x i • (Pi.single i 1 : Point 2) = x := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single x
  apply congrArg (-3 * f x - ·)
  simpa only [map_sum, map_smul, smul_eq_mul, axisDerivative, lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using congrArg (fderiv ℝ f x) hv

theorem generator_tsupport (f : RealTest) : tsupport ⇑(generator f) ⊆ tsupport ⇑f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  rw [generator_apply, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h,
    zero_apply, mul_zero, sub_zero]

theorem generator_compact {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(generator f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (generator_tsupport f)

theorem generator_pull (A : Point 2 ≃L[ℝ] Point 2) (f : RealTest) :
    generator (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A (generator f) := by
  ext x
  simp only [generator_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, A.comp_right_fderiv]
  rfl

theorem generator_rotation (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (f : RealTest) :
    generator (rotationRealTestCLM Q hQ f) = rotationRealTestCLM Q hQ (generator f) :=
  generator_pull (rotationPointEquiv Q hQ) f

theorem generator_probe (r : Spacing) (f : RealTest) :
    generator (Dilation.probe r f) = Dilation.probe r (generator f) :=
  generator_pull (Dilation.space r) f

theorem continuous_spacing : Continuous spacing :=
  (Real.continuous_exp.comp continuous_neg).subtype_mk _

theorem tendsto_spacing : Tendsto spacing atTop atBot := by
  refine tendsto_atBot.mpr fun a => ?_
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const a.property).mono
    fun _ h => h.le

theorem spacing_antitone : Antitone spacing :=
  fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg h)

/-- This identity holds for the entire positive real spacing parameter. -/
theorem spacing_add (t u : ℝ) :
    spacing (t + u) = Dilation.mesh (spacing u) (spacing t) := by
  apply Subtype.ext
  simp only [spacing, Dilation.mesh, neg_add, Real.exp_add, mul_comm]

theorem hasDerivAt_density (f : RealTest) (x : Point 2) (t : ℝ) :
    HasDerivAt (fun s => (spacing s).val ^ 3 * f ((spacing s).val • x))
      ((spacing t).val ^ 3 * generator f ((spacing t).val • x)) t := by
  have ha : HasDerivAt (fun s => (spacing s).val) (-(spacing t).val) t := by
    simpa only [spacing, Pi.neg_apply, mul_neg, mul_one] using (hasDerivAt_id' t).neg.exp
  have hf := (f.hasFDerivAt _).comp_hasDerivAt t (ha.smul_const x)
  refine ((ha.pow 3).fun_mul hf).congr_deriv ?_
  simp only [generator_apply, Function.comp_apply, neg_smul, map_neg]
  norm_num
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
