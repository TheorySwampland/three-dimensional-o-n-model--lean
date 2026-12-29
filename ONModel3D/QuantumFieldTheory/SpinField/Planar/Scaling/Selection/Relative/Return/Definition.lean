module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-! A narrow intersection of a finite ordinary bridge with a lattice layer.
The height is relative to the chosen origin. Repeated visits and both
ends of the bridge are retained in the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary ordinary_total response_le_twoPoint)
open scoped ENNReal

variable {Λ : Finset Site}

def narrow (z : ℤ) (r : ℕ) (w : List ↥Λ) : Prop :=
  ∀ i ∈ w, ∀ j ∈ w, i.val 0 = z → j.val 0 = z → i.val - j.val ∈ box r

open scoped Classical in
def mass (z : ℤ) (r : ℕ) (a b : ↥Λ) : ℝ≥0∞ :=
  ∑' w, if narrow z r w then ordinary (freeGraph betaChi_pos.le Λ) 1 a b w else 0

theorem mass_le {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (z : ℤ) (r : ℕ) (a b : ↥Λ) :
    mass z r a b ≤ ENNReal.ofReal (twoPoint ν (b.val - a.val)) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (response_le_twoPoint hν le_rfl a b))
  rw [← ordinary_total _ zero_le_one]
  refine tsum_le_tsum fun w => ?_
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
