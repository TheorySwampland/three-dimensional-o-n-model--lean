module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Enlarge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Signed coordinate changes of the special field and of the
normal to a shell. The cutoff itself need not be invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Metric
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.WardFlux (specialField special_smooth)
open Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open scoped Topology ContDiff

variable (ρ : CubeAction) {d : ℝ}

def frame (ρ : CubeAction) : Point 2 ≃L[ℝ] Point 2 :=
  { (Grid.Cube.point ρ.1 ρ.2).toEquiv with
    map_add' := Grid.turn_add _
    map_smul' := Grid.turn_smul _
    continuous_toFun := Grid.continuous_turn.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := Grid.continuous_turn.comp (continuous_const.prodMk continuous_id) }

theorem frame_apply (x : Point 2) (i : Fin 3) : frame ρ x i = sign ρ i * x (ρ.1 i) :=
  Grid.Cube.coord _ _ _ _

theorem frame_norm (x : Point 2) : ‖frame ρ x‖ = ‖x‖ := by
  have he (i) : ‖frame ρ x i‖ = ‖x (ρ.1 i)‖ := by
    rw [frame_apply,sign]
    cases ρ.2 i <;> simp [Stress.direction]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [he]
    exact norm_le_pi_norm _ _
  simpa only [he,Equiv.apply_symm_apply] using norm_le_pi_norm (frame ρ x) (ρ.1.symm i)

theorem symm_norm (x : Point 2) : ‖(frame ρ).symm x‖ = ‖x‖ := by
  rw [← frame_norm ρ ((frame ρ).symm x),ContinuousLinearEquiv.apply_symm_apply]

theorem symm_axis (i : Fin 3) : (frame ρ).symm (QFTInfra.CFT.axis i) = sign ρ i • QFTInfra.CFT.axis (ρ.1 i) := by
  apply (frame ρ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  rw [frame_apply]
  by_cases h : j = i
  · subst j
    simp [QFTInfra.CFT.axis,sign_sq]
  simp [QFTInfra.CFT.axis,h]

theorem frame_field (x : Point 2) (k j : Fin 3) :
    specialField (frame ρ x) k j = sign ρ k * sign ρ j * specialField x (ρ.1 k) (ρ.1 j) := by
  have he : radius (frame ρ x) = radius x := Grid.turn_radius _ _
  simp only [specialField,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,frame_apply,he]
  by_cases h : j = k
  · subst j
    simp [QFTInfra.CFT.axis,sign_sq]
    linear_combination 2 * x (ρ.1 k)^2 * (sign_sq ρ k)
  simp [QFTInfra.CFT.axis,h]
  ring

def shell (ρ : CubeAction) (d : ℝ) := enlarge d ∘ (frame ρ).symm

theorem shell_smooth (d : ℝ) : ContDiff ℝ ∞ (shell ρ d) :=
  (enlarge_smooth d).comp (frame ρ).symm.contDiff

theorem shell_gradient (hd : 0 < d) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (shell ρ d) (frame ρ (d • x)) (QFTInfra.CFT.axis i) =
      sign ρ i * (d⁻¹ * fderiv ℝ disc x (QFTInfra.CFT.axis (ρ.1 i))) := by
  have he := ((enlarge_smooth d).differentiable (by simp)
    ((frame ρ).symm (frame ρ (d • x)))).hasFDerivAt.comp (frame ρ (d • x))
      (frame ρ).symm.hasFDerivAt
  rw [shell,he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  change fderiv ℝ (enlarge d) _ ((frame ρ).symm (QFTInfra.CFT.axis i)) = _
  rw [symm_axis,map_smul,smul_eq_mul,enlarge_gradient hd]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
