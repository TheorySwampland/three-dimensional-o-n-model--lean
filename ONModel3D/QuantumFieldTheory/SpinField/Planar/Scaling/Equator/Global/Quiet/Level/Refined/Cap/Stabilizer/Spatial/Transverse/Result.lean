module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse.Action

/-! Invariance under all line reflections through the center implies invariance under the full orthogonal stabilizer of the time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (axis)
open Stress (Tensor reflection)
open Stress.Geometry (radius_sq radius_pos reflection_apply reflection_orthogonal reflection_symm)
open Stress.WardFlux.Chart (axis_reflection axis_ne reflection_scale)
open Matrix

variable {A B : Tensor} {x y : Point 2}

open Critical
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Stress.Insertion.Radial (spatial clm_ext_vector vector_eq_state spatial_state)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

include s

theorem transverse {l : E} (h : ∀ n : ℂ, ‖n‖ = 1 → spatial G₀ Δ (reflection (planeLift n)) l = l)
    (B : Tensor) (hB : Bᵀ*B = 1) (he : B *ᵥ axis 0 = axis 0) :
    spatial G₀ Δ B l = l := by
  have hh (A : Tensor) (hA : Aᵀ*A = 1) (h₀ : A *ᵥ axis 0 = axis 0)
      (h₁ : A *ᵥ axis 1 = axis 1) : spatial G₀ Δ A l = l := by
    rcases Transverse.last hA h₀ h₁ with h'|h'
    · rw [h',Transverse.identity s]
    obtain ⟨n,hn,hf⟩ := Transverse.second
    rw [h',hf]
    exact h n hn
  by_cases hv : B *ᵥ axis 1 = axis 1
  · exact hh B hB he hv
  obtain ⟨n,hn,h₀,h₁⟩ := Transverse.reduce hB he hv
  have hL := Line.orthogonal hn
  have hM := Transverse.product hL hB
  have ht : Line.matrix n * (Line.matrix n * B) = B := by
    rw [Line.symm] at hL
    rw [← mul_assoc,hL,one_mul]
  rw [← ht,Transverse.compose s hL hM,hh _ hM h₀ h₁]
  exact h n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
