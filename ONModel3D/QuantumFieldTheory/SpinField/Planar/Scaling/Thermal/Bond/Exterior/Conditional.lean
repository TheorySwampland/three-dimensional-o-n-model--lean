module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Exterior.Generator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded magnetic exterior tests determine the actual conditional
expectation. The passage to all exterior events uses the positive
cuts of the tests and the finite mass of the magnetic field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Outside

open Critical Filter MeasureTheory Set
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {r : Spacing} {F : Test} {x y : Magnetic Q}

theorem integral_pair (x : Magnetic Q) (F : Test) :
    ⟪x,probe Q F⟫_ℝ = ∫ ω, F ω * x ω ∂Q.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F] with ω ho
  rw [probe,ho,RCLike.inner_apply,starRingEnd_apply,star_trivial]

theorem cut_limit (x : Magnetic Q) (F : Test) :
    Tendsto (fun n => ⟪x,probe Q (ramp F n)⟫_ℝ) atTop
      (𝓝 (∫ ω in {ω | 0 < F ω}, x ω ∂Q.toMeasure)) := by
  have hs : MeasurableSet {ω | 0 < F ω} := F.continuous.measurable measurableSet_Ioi
  simp only [integral_pair]
  rw [← integral_indicator hs]
  refine tendsto_integral_of_dominated_convergence (fun ω => ‖x ω‖)
    (fun n => (ramp F n).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
    ((Lp.memLp x).integrable one_le_two).norm (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_bound F n ω)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ramp_eventually F ω] with n hn
  by_cases hh : 0 < F ω
  · rw [hn,ite_eq_left hh,one_mul,indicator_of_mem hh]
  rw [hn,ite_eq_right hh,zero_mul,indicator_of_notMem hh]

theorem integral_cut_eq
    (hp : ∀ F : Test, Outside r F → ⟪x,probe Q F⟫_ℝ = ⟪y,probe Q F⟫_ℝ)
    {E : Set (Field 2)} (hE : E ∈ cuts r) :
    (∫ ω in E, x ω ∂Q.toMeasure) = ∫ ω in E, y ω ∂Q.toMeasure := by
  obtain ⟨F,hF,rfl⟩ := hE
  exact tendsto_nhds_unique_of_eventuallyEq (cut_limit x F) (cut_limit y F)
    (Eventually.of_forall fun n => hp _ (hF.ramp_outside n))

theorem integral_event_eq
    (hp : ∀ F : Test, Outside r F → ⟪x,probe Q F⟫_ℝ = ⟪y,probe Q F⟫_ℝ)
    {E : Set (Field 2)} (hE : MeasurableSet[exteriorSigma r] E) :
    (∫ ω in E, x ω ∂Q.toMeasure) = ∫ ω in E, y ω ∂Q.toMeasure := by
  have hu : univ ∈ cuts r := by
    refine ⟨1, fun _ _ _ => rfl,?_⟩
    ext ω
    exact iff_of_true (mem_univ _) (show (0 : ℝ) < 1 from one_pos)
  have he := integral_cut_eq hp hu
  rw [setIntegral_univ,setIntegral_univ] at he
  have hx := (Lp.memLp x).integrable one_le_two
  have hy := (Lp.memLp y).integrable one_le_two
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => (∫ ω in E, x ω ∂Q.toMeasure) = ∫ ω in E, y ω ∂Q.toMeasure)
    (generated r) (cuts_pi r) (by simp) (fun _ => integral_cut_eq hp) ?_ ?_ E hE
  · intro A hA hi
    rw [setIntegral_compl (exteriorSigma_le r _ hA) hx,
      setIntegral_compl (exteriorSigma_le r _ hA) hy,he,hi]
  intro A hd hA hi
  have hmeas (i : ℕ) := exteriorSigma_le r _ (hA i)
  rw [integral_iUnion hmeas hd hx.integrableOn,integral_iUnion hmeas hd hy.integrableOn]
  exact tsum_congr hi

theorem conditional
    (hp : ∀ F : Test, Outside r F → ⟪x,probe Q F⟫_ℝ = ⟪y,probe Q F⟫_ℝ)
    (hy : AEStronglyMeasurable[exteriorSigma r] y Q.toMeasure) :
    y =ᵐ[Q.toMeasure] Q.toMeasure[⇑x | exteriorSigma r] :=
  ae_eq_condExp_of_forall_setIntegral_eq (exteriorSigma_le r) ((Lp.memLp x).integrable one_le_two)
    (fun _ _ _ => ((Lp.memLp y).integrable one_le_two).integrableOn)
    (fun _ hE _ => (integral_event_eq hp hE).symm) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Outside
