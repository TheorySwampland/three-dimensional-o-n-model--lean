module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Distortion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The differential of the extended map is invertible at every
point. This supplies a smooth inverse for transporting the corrected
clock back to physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

def inverse (s : ℝ) := Function.invFun (total s)

theorem Small.bijective (h : Small s) : Function.Bijective (total s) := by
  obtain ⟨F,hF⟩ := h.homeo
  rw [← hF]
  exact F.bijective

theorem Small.left (h : Small s) (x : Point 2) : inverse s (total s x) = x :=
  Function.leftInverse_invFun h.bijective.1 x

theorem Small.right (h : Small s) (x : Point 2) : total s (inverse s x) = x :=
  Function.rightInverse_invFun h.bijective.2 x

theorem Small.regular (h : Small s) (x : Point 2) :
    ∃ D : Point 2 ≃L[ℝ] Point 2, HasFDerivAt (total s) (D : Point 2 →L[ℝ] Point 2) x := by
  let L := fderiv ℝ (total s) x
  have hi : Function.Injective L.toLinearMap := by
    intro y z he
    have hz : L (y-z) = 0 := by rw [map_sub,sub_eq_zero]; exact he
    have hb := (L - ContinuousLinearMap.id ℝ _).le_of_opNorm_le (h x).2.2 (y-z)
    change ‖L (y-z) - (y-z)‖ ≤ 1/8 * ‖y-z‖ at hb
    rw [hz,zero_sub,norm_neg] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [hb]) (norm_nonneg _)))
  refine ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,?_⟩
  exact (h.smooth.differentiable (by simp) x).hasFDerivAt

theorem Small.inverse_smooth (h : Small s) : ContDiff ℝ ∞ (inverse s) := by
  obtain ⟨F,hF⟩ := h.homeo
  have he : ⇑F.symm = inverse s := by
    funext y
    apply h.bijective.1
    rw [h.right,← hF,F.apply_symm_apply]
  choose D hD using h.regular
  rw [← he]
  apply F.contDiff_symm (f₀' := D)
  · rw [hF]
    exact hD
  rw [hF]
  exact h.smooth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
