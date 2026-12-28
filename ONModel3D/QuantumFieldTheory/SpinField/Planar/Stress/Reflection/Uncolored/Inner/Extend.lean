module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Record

/-!
# Enlarging the observed set in a bond record

When the extra internal weight is invariant under the same flips,
the observation may be enlarged without revealing any extra edges.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open StatisticalMechanics.LayerBridge.Twist

variable {V E : Type} [DecidableEq V] [Fintype E]
    {S S' B : Finset V} {x y : E → V} {L : E → ℝ} {q : V → V} {F : (V → Circle) → ℝ}

theorem IsRecord.extend (h : IsRecord S B x y L q F) (hs : S ⊆ S')
    (hm : ∀ i ∈ S', q i ∈ S')
    (he : ∀ a r, graphWeight x y (inside S' x y L - inside S x y L) (flip q r a) =
      graphWeight x y (inside S' x y L - inside S x y L) a) :
    IsRecord S' B x y L q F := by
  refine ⟨hm, h.nonneg, h.continuous, fun z w e => h.support z w (fun i hi => e i (hs hi)),
    h.compatible, ?_⟩
  intro a r
  have hw (z) : graphWeight x y (inside S' x y L) z =
      graphWeight x y (inside S x y L) z *
        graphWeight x y (inside S' x y L - inside S x y L) z := by
    rw [← graphWeight_add, add_sub_cancel]
  rw [hw, hw a, ← mul_assoc, h.invariant, he, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
