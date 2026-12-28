module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal

/-!
# Finite Gaussian grids and the two affine strain readings

The chain sum uses exactly the root, diameter cutoff, axis labels and
factorials in `Grid.chain`. The only omitted terms have a long edge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {α : Type} [Fintype α] (T : Grid.Table α) (ν : Grid.Law)
    (y : α × Fin 2 → ℝ) (M : ℝ)

theorem affine_root (c : Part) (n : ℕ) :
    rooted T ν y M (affineJet (polarization c)) (affineFlux (polarization c)) n =
      Grid.chain ν M c T y n := by
  simp only [rooted, Grid.chain, atTuple, coefficient_affine]

theorem grid_sum (c : Part) :
    let D := Table.ofPosterior T.pos ν T.signal T.velocity y
    let J := affineJet (polarization c)
    let I := affineFlux (polarization c)
    (∑ j, Grid.strain ν M c {T with root := j} y) + defect T ν y M J I =
      D.pairSum J + D.tripleSum J I := by
  simpa only [affine_root, Grid.strain] using root_pair_triple T ν y M
    (affineJet (polarization c)) (affine_closed (polarization_trace c))

theorem grid_identity (c : Part) :
    let D := Table.ofPosterior T.pos ν T.signal T.velocity y
    let J := affineJet (polarization c)
    let I := affineFlux (polarization c)
    (∑ j, Grid.strain ν M c {T with root := j} y) - D.positionSum J =
      D.pairError J + D.tripleError J (I 0) - defect T ν y M J I := by
  have he := (affine_closed (polarization_trace c)).potential 0
  have ht := (Table.ofPosterior T.pos ν T.signal T.velocity y).assembly
    (affineJet (polarization c)) (affineFlux (polarization c) 0)
  rw [he.1] at ht
  dsimp only
  linear_combination grid_sum T ν y M c + ht

theorem grid_error_bound (c : Part)
    {U : Ordered (Table.ofPosterior T.pos ν T.signal T.velocity y)}
    {e f d : ℝ} (hp : U.VertexError (affineJet (polarization c)) e)
    (ht : U.EdgeError (affineJet (polarization c)) (affineFlux (polarization c) 0) f)
    (hf : 0 ≤ f) (hd : |defect T ν y M (affineJet (polarization c))
      (affineFlux (polarization c))| ≤ d) :
    let D := Table.ofPosterior T.pos ν T.signal T.velocity y
    |(∑ j, Grid.strain ν M c {T with root := j} y) - D.positionSum (affineJet (polarization c))| ≤
      36 * Fintype.card α * e + 108 * (Fintype.card α : ℝ) ^ 2 * f + d := by
  dsimp only
  rw [grid_identity T ν y M c]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hp.bound (ht.bound hf
      ((affine_closed (polarization_trace c)).potential 0).2))) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
