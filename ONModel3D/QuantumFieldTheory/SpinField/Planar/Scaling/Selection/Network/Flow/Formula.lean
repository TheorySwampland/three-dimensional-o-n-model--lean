module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Coefficient

/-! The entries of the ladder matrices and their products with the dual.
The compensation is displayed explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

namespace Frame

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ}

theorem scale_read {P : Type*} [MeasurableSpace P] (F : Frame κ) (o : F.Tables)
    (σ : P → Family) (hσ : Measurable σ) (m : P → ℝ) (hm : Measurable m) (V : Family → ℝ) (p : P)
    (h : |m p| * F.fee (σ p) ≤ F.bound) :
    (F.scale (F.read o σ hσ) Weight.one m hm).form V p = m p * V (σ p) :=
  congrArg (· * V (σ p)) (Weight.trim_one F.ratio.property F.cost_pos hσ (u := m) h)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

theorem ladders_form (h : F.Paid N F.bound) (o : F.Tables) (V : Family → ℝ) (n : ℕ) (i j : κ) :
    (F.ladders o).form V (n,i,j) =
      F.rung n * ∑ q : Fin F.ends.count × Fin F.ends.count,
        (F.ends.left i q.1 * F.ends.right j q.2) * V (F.bridge q.1 q.2 n) := by
  unfold ladders Symbol.sum
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  erw [scale_read]
  · exact mul_assoc _ _ _
  · exact h.bridge q.1 q.2 i j n

theorem pairing_form (h : F.Paid N F.bound) (o : F.Tables) (V : Family → ℝ) (i j : κ) :
    (F.pairing o).form V (i,j) =
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        (F.ends.left i q.1 * F.ends.right j q.2) * V (F.bridge q.1 q.2 0) := by
  change (F.ladders o).form V (0,i,j) = _
  rw [ladders_form h,rung,one_mul]

theorem rungs_form (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one)
    (V : Family → ℝ) (n : ℕ) (i j : κ) :
    (F.rungs D hD).form V (n,i,j) = ∑ l, (F.ladders o).form V (n+1,i,l) * D.form V (l,j) := rfl

theorem dual_form (hV : Steady F.cost F.period_pos o V)
    (h : IsUnit (matrix (bounded ((F.pairing o).form V)))) (i j : κ) :
    (F.dual hV h).form V (i,j) = entry i j (Ring.inverse (matrix (bounded ((F.pairing o).form V)))) :=
  Symbol.inverse_form _ _ _ _ _ _ _

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
