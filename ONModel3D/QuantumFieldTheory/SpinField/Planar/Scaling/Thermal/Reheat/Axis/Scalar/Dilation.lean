module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Dilation

/-! Before any scale invariance, the same thermal spin readings give the
kernel at both radii. Each changed field unit contributes its own factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation
open Stress (position)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}

theorem kernel_action (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (r : ℝ) (hr : 0 < r)
    {n : ℕ} (l : Fin n → Fin 2) (x : Config 2 n) (hi : Function.Injective x) :
    Equator.Magnetic.kernel (action (Real.log r) Q) n l x =
      (Real.sqrt (profile Q r))⁻¹ ^ n * Equator.Magnetic.kernel Q n l (r • x) := by
  have hp := (hg.orbit hη hc hC hS hQ).strict.positive r hr
  obtain ⟨b,a,z,h⟩ := hQ
  have h' : Realization S b (zoomMesh r hr ∘ a) (fun i => zoomUnit (z i) hp)
      (action (Real.log r) Q) := by
    rw [action, flow, Real.exp_log hr]
    exact h.dilate hS hg hη hc hr hp
  let y (i : ℕ) := Collision.cell (zoomMesh r hr (a i)) ∘ x
  have ht : Tendsto (fun i => position (zoomMesh r hr (a i)) ∘ y i) atTop (𝓝 x) :=
    Equator.Magnetic.rounded_limit (zoomMesh_vanishing h.fine hr) tendsto_const_nhds
  have hu : Tendsto (fun i => position (a i) ∘ y i) atTop (𝓝 (r • x)) := by
    refine (ht.const_smul r).congr fun i => ?_
    funext j k
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, position, zoomMesh, Dilation.mesh]
    field_simp
  have hi' : Function.Injective (r • x) :=
    fun _ _ he => hi (smul_right_injective _ hr.ne' he)
  have h₁ := h'.moving hS l hi (x := y) ht
  have h₂ := (h.moving hS l hi' hu).const_mul ((Real.sqrt (profile Q r))⁻¹ ^ n)
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun i => ?_)
  simp only [zoomUnit, mul_pow, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
