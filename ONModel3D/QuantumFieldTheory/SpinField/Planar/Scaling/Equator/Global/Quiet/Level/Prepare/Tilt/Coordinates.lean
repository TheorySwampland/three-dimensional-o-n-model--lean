module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import UniqueCFT.Field.GNS.SchwartzMotion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuity of the rotated Hermite coordinates. Each coordinate uses
a real Schwartz test in one color, so it suffices to vary one linear
coordinate change in the topology of real Schwartz functions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter Matrix OrderedPhase QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis)
open scoped Topology

private def tiltEquiv (θ : ℝ) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { Matrix.mulVecLin (tiltMatrix (-θ)) with
      invFun := fun x => tiltMatrix θ *ᵥ x
      right_inv := tiltMatrix_cancel θ
      left_inv := fun x => by
        change tiltMatrix θ *ᵥ (tiltMatrix (-θ) *ᵥ x) = x
        rw [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,one_mulVec] }

theorem tilt_real_zero (w : Field 2) (i : Fin (2:ℕ+).val) (f : RealTest) :
    Tendsto (fun θ => tiltField θ w (componentTest i f)) (𝓝 0) (𝓝 (w (componentTest i f))) := by
  have hc : Continuous (fun θ => (tiltEquiv θ).toContinuousLinearMap) := by
    refine continuous_clm_apply.mpr fun x => ?_
    change Continuous fun θ => tiltMatrix (-θ) *ᵥ x
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [tiltMatrix,mulVec,dotProduct,Fin.sum_univ_succ] <;> fun_prop
  have h₀ : (tiltEquiv 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ (Point 2) := by
    ext x : 1
    change tiltMatrix (-0) *ᵥ x = x
    rw [neg_zero,tiltMatrix_id,one_mulVec]
  have ht := UniqueCFT.GNS.tendsto_schwartz_comp (e := tiltEquiv) (hc.tendsto' 0 _ h₀) f
  refine (((component (N := 2) i w).continuous.tendsto f).comp ht).congr fun θ => ?_
  change w (componentTest i (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (tiltEquiv θ) f)) = _
  rw [tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun x => ?_)
  rw [tiltTest_apply,componentTest_apply,componentTest_apply]
  rfl

/-- Rotation is continuous in the countable coordinates that generate the
Borel space of the magnetic law. -/
theorem tilt_coordinates (w : Field 2) :
    Continuous (fun θ => fieldCoordinates (tiltField θ w)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  apply tendsto_pi_nhds.mpr
  intro i
  have hs : Tendsto (fun t => t - θ) (𝓝 θ) (𝓝 0) :=
    continuous_id.sub continuous_const |>.tendsto' _ _ (sub_self θ)
  refine ((tilt_real_zero (tiltField θ w) i.1 (hermiteBasis i.2)).comp hs).congr fun t => ?_
  rw [Function.comp_apply,tiltField_add,sub_add_cancel]
  rfl

theorem coordinates_comap :
    (inferInstance : MeasurableSpace (Field 2)) = MeasurableSpace.comap (fieldCoordinates (N := 2))
      (inferInstance : MeasurableSpace (Fin 2 × ℕ → ℝ)) := by
  have hc := continuous_fieldCoordinates (N := 2)
  refine le_antisymm ?_ hc.measurable.comap_le
  rw [BorelSpace.measurable_eq (α := Field 2),borel_eq_generateFrom_isClosed]
  apply MeasurableSpace.generateFrom_le
  intro A hA
  have hs := (field_sigmaCompactSpace 2).isSigmaCompact_univ.of_isClosed_subset
    (show IsClosed A from hA) (Set.subset_univ _)
  refine ⟨fieldCoordinates '' A,?_,fieldCoordinates_injective.preimage_image A⟩
  obtain ⟨K,hK,hcov⟩ := hs.image hc
  rw [← hcov]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
