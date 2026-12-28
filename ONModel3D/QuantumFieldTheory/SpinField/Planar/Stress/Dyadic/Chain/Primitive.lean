module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Symmetry

/-!
# Vertex and edge primitives for a divergence-free test

A triangle flux may come from a globally truncated edge potential.
Including that potential in the edge primitive makes the two
successive boundary operations explicit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

abbrev Potential := Point 2 → Point 2 → ℝ

def meanPair (J : Jet) (x y : Point 2) : Motion := (1 / 2 : ℝ) • (J x + J y)

def vertexChain (J : Jet) (x : Point 2) := first x (J x)

def edgeChain (J : Jet) (H : Potential) (x y : Point 2) (p q r : Probe) : ℝ :=
  second x y (meanPair J x y) p q r - H x y * triVolume p q r

theorem vertex_boundary (J : Jet) (x : Point 2) :
    boundary (vertexChain J x) = J x := boundary_first _ _

theorem edge_boundary (J : Jet) (H : Potential) (x y : Point 2) :
    faceBoundary (edgeChain J H x y) = fun p q =>
      first y (meanPair J x y) p q - first x (meanPair J x y) p q := by
  have he (p : Probe) :
      boundary (fun a b => edgeChain J H x y a b p) =
      boundary (fun a b => second x y (meanPair J x y) a b p) := by
    simp [boundary, edgeChain, triVolume, axisR]
  rw [← boundary_second]
  funext p q
  rw [faceBoundary, faceBoundary, he, he]

theorem edge_swap (J : Jet) (H : Potential) (x y : Point 2) (p q r : Probe) :
    edgeChain J H x y q p r = -edgeChain J H x y p q r := by
  rw [edgeChain, edgeChain, second_swap x y _ p q r, volume_swap p q r]
  ring

theorem edge_cycle (J : Jet) (H : Potential) (x y : Point 2) (p q r : Probe) :
    edgeChain J H x y q r p = edgeChain J H x y p q r := by
  rw [edgeChain, edgeChain, second_cycle_probe x y _ p q r, volume_cycle p q r]

theorem edge_reverse (J : Jet) {H : Potential} (h : ∀ x y, H y x = -H x y)
    (x y : Point 2) (p q r : Probe) :
    edgeChain J H y x p q r = -edgeChain J H x y p q r := by
  rw [edgeChain, edgeChain, second_reverse x y, h x y, meanPair, meanPair, add_comm (J y)]
  ring

theorem two_primitive (J : Jet) (H : Potential) (x y : Point 2) (p q : Probe) :
    two J x y p q = vertexChain J y p q - vertexChain J x p q -
      faceBoundary (edgeChain J H x y) p q := by
  rw [edge_boundary]
  simp only [two, vertexChain, meanPair, first_sub, first_smul, first_add]
  ring

theorem delta_eq (J : Jet) (x y z : Point 2) :
    delta J x y z = meanPair J x y - centroidMotion J x y z := by
  unfold delta meanPair centroidMotion
  module

theorem three_primitive (J : Jet) (H : Potential) (x y z : Point 2) (p q r : Probe) :
    three J (edgeFlux H) x y z p q r = edgeChain J H y z p q r -
      edgeChain J H x z p q r + edgeChain J H x y p q r := by
  have h₁ : centroidMotion J y z x = centroidMotion J x y z := by
    unfold centroidMotion
    rw [add_assoc (J x), add_comm (J x)]
  have h₂ : centroidMotion J z x y = centroidMotion J x y z := by
    unfold centroidMotion
    rw [add_assoc (J z), add_comm (J z)]
  have h₃ : meanPair J z x = meanPair J x z := by
    unfold meanPair
    rw [add_comm (J z) (J x)]
  simp only [three, delta_eq, h₁, h₂, h₃, second_sub, edgeFlux, edgeChain,
    second_reverse x z]
  linear_combination -second_cycle x y z (centroidMotion J x y z) p q r

theorem ClosedFlux.potential {I : Flux} (h : ClosedFlux I) (o : Point 2) :
    edgeFlux (I o) = I ∧ ∀ x y, I o y x = -I o x y := by
  refine ⟨?_, fun x y => h.swap_last o x y⟩
  funext x y z
  rw [edgeFlux]
  linear_combination -h.closed o x y z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
