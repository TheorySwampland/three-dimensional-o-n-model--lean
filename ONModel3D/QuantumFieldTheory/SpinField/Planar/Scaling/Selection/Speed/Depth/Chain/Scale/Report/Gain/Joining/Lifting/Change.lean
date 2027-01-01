module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Regular
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Convert the measured operator to a linear equivalence on the
neighborhood where it is invertible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change

open Filter Real
open scoped Classical Topology Ring

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {C d : ℝ}
    {D S : F ≃ₗ[ℝ] F} {P : F ≃ₗ[ℝ] G}
    {ι : Type} {l : Filter ι} {M : ι → F →L[ℝ] F}

def action (T : F →L[ℝ] F) : F ≃ₗ[ℝ] F :=
  if h : IsUnit T then (ContinuousLinearEquiv.ofUnit h.unit).toLinearEquiv
  else LinearEquiv.refl ℝ F

theorem action_eq {T : F →L[ℝ] F} (h : IsUnit T) (z : F) : action T z = T z := by
  rw [action,dite_eq_left h]
  rfl

theorem inverse_eq {T : F →L[ℝ] F} (h : IsUnit T) (z : F) :
    (action T).symm z = T⁻¹ʳ z := by
  apply (action T).injective
  rw [LinearEquiv.apply_symm_apply,action_eq h]
  exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) z).symm

variable [FiniteDimensional ℝ F]

def linear (D : F ≃ₗ[ℝ] F) : F →L[ℝ] F := D.toLinearMap.toContinuousLinearMap

theorem inverse_limit (h : Tendsto M l (𝓝 (linear D))) :
    (∀ᶠ i in l, IsUnit (M i)) ∧
    Tendsto (fun i => (M i)⁻¹ʳ) l (𝓝 (linear D.symm)) := by
  let := FiniteDimensional.completeSpace ℝ F
  let U : (F →L[ℝ] F)ˣ :=
    ⟨linear D,linear D.symm,ContinuousLinearMap.ext D.apply_symm_apply,
      ContinuousLinearMap.ext D.symm_apply_apply⟩
  have ht : Tendsto M l (𝓝 (U : F →L[ℝ] F)) := h
  have hv := (NormedRing.inverse_continuousAt U).tendsto.comp ht
  rw [Ring.inverse_unit] at hv
  exact ⟨ht.eventually (Units.nhds U),hv⟩

theorem action_limit (h : Tendsto M l (𝓝 (linear D))) (z : F) :
    Tendsto (fun i => (action (M i)).symm z) l (𝓝 (D.symm z)) := by
  obtain ⟨hu,hv⟩ := inverse_limit h
  have hc : Continuous (fun T : F →L[ℝ] F => T z) := continuous_id.clm_apply continuous_const
  refine ((hc.tendsto _).comp hv).congr' ?_
  exact hu.mono fun i hi => (inverse_eq hi z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change
end
