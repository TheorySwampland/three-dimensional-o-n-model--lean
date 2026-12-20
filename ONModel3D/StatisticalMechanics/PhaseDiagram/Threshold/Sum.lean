module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutBound

/-! Summing the two ends of each periodic crossing bond over the outer tail,
continuity/cut.md, lines 85–125. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open QuantumFieldTheory.SpinField.Critical

def edge (N : ℕ+) (β : ℝ) (L : Side) (y : Cube L) (e : LatticeBond) : ℝ :=
  pair N β (project L) 0 (project L e.1 - y) +
    pair N β (project L) 0 (project L (target e) - y)

theorem tail_step (N : ℕ+) {β : ℝ} (hb : 0 ≤ β) (L : Side) (r : ℕ)
    (hc : ∀ y ∈ outside L r, (N:ℝ) * pair N β (project L) 0 y ≤
      β * Real.exp 2 * ∑ e ∈ Cut.crossing (box r),
        Cut.edgeSum (torusState N β (project L)) 0 e * edge N β L y e)
    (m : ℕ) : tail N β L (m+(r+1)) ≤
      Cut.ratio β (torusState N β (project L)) r * tail N β L m := by
  have hs : outside L (m+(r+1)) ⊆ outside L r := outside_anti L (by omega)
  have h := Finset.sum_le_sum (s := outside L (m+(r+1))) fun y hy => hc y (hs hy)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  refine h.trans ?_
  calc
    _ ≤ β * Real.exp 2 * ∑ e ∈ Cut.crossing (box r),
          Cut.edgeSum (torusState N β (project L)) 0 e * (tail N β L m + tail N β L m) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by positivity)
      have hp := (positive_torus N hb (project L)).twoPoint_nonneg
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (hp _) (hp _))
      obtain ⟨h₁,h₂⟩ := Cut.crossing_ends he
      simp only [edge, Finset.sum_add_distrib]
      exact add_le_add (translated_tail N hb L m h₁) (translated_tail N hb L m h₂)
    _ = _ := by
      rw [← Finset.sum_mul, Cut.ratio, Cut.mass]
      field_simp
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
