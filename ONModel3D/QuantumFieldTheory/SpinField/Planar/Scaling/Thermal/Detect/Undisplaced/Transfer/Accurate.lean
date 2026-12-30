module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Sensor

/-! The motion of a ready plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Variation Posterior

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν : Grid.Law}
    {h : WindowData T.pos T.signal T.velocity} {U : Acceleration h}
    {W : Grid.Window} {k L : ℕ} {R D C B c : ℝ}

theorem Central.motion (h₀ : Central U ν L) (p : Part) (hC : 1 ≤ C)
    (hsched : Report.Schedule β ν W k R D L)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ (L : ℝ))
    (hpos : ∀ i, ‖T.pos i‖ ≤ C)
    (hs : ∀ u, Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (T.signal u))
    (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ u, Controlled ν c B (T.signal u))
    (hd : ∀ i a j, Controlled ν c B (h.drive i (Chain.probe a) j))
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain
end
