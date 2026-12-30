module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Time

/-! Rescaling from shell coordinates to physical coordinates does
not change the shear acting on a stress insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Travel

open QFTInfra.Foundation QFTInfra.CFT Filter
open Thermal.Exclusion.Delete.Exterior
open Shell (Slots Valid region velocity)
open Shell.Flow (Ready shear chart)
open Planar.Stress.Multiple.Expansion.Window (Block)
open scoped Topology ContDiff

variable {R ρ t Δ : ℝ} {u : Slots} {b : Block} {n : ℕ} {y : Point 2}

open Planar.Stress.WardFlux (jac)
open Cap.Flow (rigid)

private theorem field_jac (hR : 0 < R) (hr : Ready ρ t) (u : Slots) (y : Point 2)
    (a d : Fin 3) :
    jac (field R u ρ t) (R • y) a d = jac (rigid (Packing.sites u) ρ t) y a d := by
  let L (z : Point 2) := R • z
  let V (z : Point 2) := rigid (Packing.sites u) ρ t z a
  let F (z : Point 2) := field R u ρ t z a
  have hL : HasFDerivAt L (R • ContinuousLinearMap.id ℝ (Point 2)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul R
  have he : F ∘ L = R • V := by
    funext z
    simp only [Function.comp_apply,F,field,L,V,inv_smul_smul₀ hR.ne',Pi.smul_apply]
  have hf : DifferentiableAt ℝ F (L y) :=
    (contDiff_pi.mp (field_smooth hr R u) a).differentiable (by simp) _
  have hv : DifferentiableAt ℝ V y :=
    (contDiff_pi.mp (Cap.Flow.rigid_smooth hr (Packing.sites u)) a).differentiable (by simp) _
  have h := hf.hasFDerivAt.comp y hL
  rw [he] at h
  have hj := congrArg (fun f : Point 2 →L[ℝ] ℝ => f (axis d))
    (h.unique (hv.hasFDerivAt.const_smul R))
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hj
  exact mul_left_cancel₀ hR.ne' hj

theorem field_shear (hR : 0 < R) (hr : Ready ρ t) (u : Slots) (y : Point 2) :
    shear (field R u ρ t) (R • y) = shear (rigid (Packing.sites u) ρ t) y := by
  simp only [shear, Shell.Flow.strain, field_jac hR hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Travel
end
