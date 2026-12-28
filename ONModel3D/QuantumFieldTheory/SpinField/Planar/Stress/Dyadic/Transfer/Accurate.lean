module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Table

/-! Use the central report estimate row by row. The sum over
vertices and edges is charged only after the true expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Variation Posterior

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν : Grid.Law}
    {h : WindowData T.pos T.signal T.velocity} {U : Acceleration h}
    {W : Grid.Window} {k L : ℕ} {R D C B c : ℝ}

/-- The central ball for both orders of derivatives, with no
condition on the law outside this ball. -/
def Central {x : I → Point 2} {S : I × Fin 2 → Observable} {V : I → Label → Fin 2 → Observable}
    {h : WindowData x S V} (U : Acceleration h) (ν : Grid.Law) (L : ℕ) : Prop :=
  ∀ y : I × Fin 2 → ℝ, (∑ i, (y i) ^ 2) ≤ (L : ℝ) ^ 4 →
    (∀ j a b, |(U.ordered ν y).totalPair j a b| ≤ Real.exp (-((L : ℝ) ^ 6))) ∧
    (∀ j l, j ≠ l → ∀ a b d,
      |(U.ordered ν y).totalTriple j l a b d| ≤ Real.exp (-((L : ℝ) ^ 6)))

def rowCost (I : Type) [Fintype I] (C L : ℝ) :=
  36 * Fintype.card I * (504 * C ^ 2 * Real.exp (-(L ^ 2))) +
    108 * (Fintype.card I : ℝ) ^ 2 * (8192 * C ^ 3 * Real.exp (-(L ^ 2)))

theorem Central.motion (h₀ : Central U ν L) (p : Part) (hC : 1 ≤ C)
    (hsched : Report.Schedule ν W k R D L)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ (L : ℝ))
    (hpos : ∀ i, ‖T.pos i‖ ≤ C)
    (hs : ∀ u, Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (T.signal u))
    (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ u, Controlled ν c B (T.signal u))
    (hd : ∀ i a j, Controlled ν c B (h.drive i (probe a) j))
    (hu : ∀ i a b j, Controlled ν c B (U.change i a b j))
    (hle : Acceleration.orderedPrice c B * (1 + (L : ℝ)) ^ 10 ≤ Real.exp ((L : ℝ) ^ 2)) :
    MotionBound T ν p (rowCost I C L) := by
  have hq : Acceleration.orderedPrice c B * Grid.dimension I ^ 10 ≤
      Real.exp ((L : ℝ) ^ 2) := by
    have hy : Grid.dimension I ≤ 1 + (L : ℝ) := add_le_add le_rfl hm
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Grid.dimension_pos I).le hy 10)
      (Acceleration.orderedPrice_pos hc hB).le) hle
  unfold rowCost
  have hC' := zero_le_one.trans hC
  refine MotionBound.of_rows p (fun z => U.ordered ν (Grid.report T z.1 z.2))
    (by positivity) ?_ ?_
  · intro j a b
    have hi := (U.totalPair_square hc hB hS hd hu j a b).mono hq
    have hv := hsched.row (T := T) hm hs (f := fun y => (U.ordered ν y).totalPair j a b)
      hi (fun y hy => (h₀ y hy).1 j a b)
    exact hv.mul (affine_vertex_bound p hC (hpos j) a b)
  intro j l hjl a b d
  have hi := (U.totalTriple_square hc hB hS hd hu j l a b d).mono hq
  have hv := hsched.row (T := T) hm hs
    (f := fun y => (U.ordered ν y).totalTriple j l a b d) hi
    (fun y hy => (h₀ y hy).2 j l hjl a b d)
  exact hv.mul (affine_edge_bound p hC (hpos j) (hpos l) a b d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
