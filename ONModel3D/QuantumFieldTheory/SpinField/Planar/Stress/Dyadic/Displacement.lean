module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Order

/-!
# Mirror displacement of the change of root
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Mesh.Root (shiftSum total first)

/-- The cell displacements in the update array are integers. Their first
moments occur inside the mirror norm, so their reflection parity is
available for subsequent estimates. The quadratic remainder only uses
the individual centered readings. -/
theorem shiftSum_le (hν : IsFreeBoundaryState betaChi ν) {W : Site → Observable}
    (hW : ∀ u ∈ box r, InBox ν r (W u)) (hr : 0 < r) (hs : 8 * r ≤ s) :
    mirror ν (shiftSum r W) s ≤ mirror ν (total r W) s +
      cost / s * (∑ i : Fin 3, mirror ν (first r W i) (s/2)) +
      cost * ((r:ℝ) / s)^2 * ∑ u ∈ box r, mirror ν (W u) (s/2) := by
  refine (decompose_le hν hW hr (by omega : r+r ≤ s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    first_le hν (first_support hW i) hr hs i))
    (Finset.sum_le_sum fun u hu => error_le hν (hW u hu) hr hs hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
