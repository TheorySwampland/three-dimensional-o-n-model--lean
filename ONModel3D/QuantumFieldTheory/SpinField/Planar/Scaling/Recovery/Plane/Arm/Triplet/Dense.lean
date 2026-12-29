module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic

/-! Componentwise density of jointly cyclic triples gives the approximation criterion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Triplet

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem approximates_of_dense (D : VonNeumannAlgebra H) {s : Set (Fin 3 → H)} (hs : Dense s)
    (h : ∀ ξ ∈ s, ∃ e, ∀ i, ξ i ∈ Cyclic.space D e) :
    Cyclic.Approximates D := by
  intro x y z ε hε
  let ξ : Fin 3 → H := ![x,y,z]
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp (hs ξ) ε hε
  obtain ⟨e,he⟩ := h q hq
  have hd' : ‖ξ-q‖ < ε := by simpa only [dist_eq_norm] using hd
  have hc (i : Fin 3) : ‖ξ i-q i‖ < ε := (norm_le_pi_norm (ξ-q) i).trans_lt hd'
  exact ⟨e,q 0,q 1,q 2,he 0,he 1,he 2,hc 0,hc 1,hc 2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Triplet
end
