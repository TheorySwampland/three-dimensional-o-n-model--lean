module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! The two-box estimate for the actual susceptibility-threshold free
XY law. All radii beyond a single threshold use the same constants.
See large-charge/chargecriterion.md (2) and (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C : ℝ}

theorem axial_upper (hν : IsFreeBoundaryState β ν) (r : ℕ) :
    axial ν r ≤ 125 * (mass ν r / (box r).card) :=
  axial_upper_of_position hν (axial_le_kernel hν) r

theorem kernel_upper (hν : IsFreeBoundaryState β ν)
    {x : Site} {r : ℕ} (hr : r ≤ Finset.univ.sup fun i => (x i).natAbs) :
    kernel ν x ≤ 125 * (mass ν r / (box r).card) :=
  (kernel_le_axial_sup hν x).trans ((axial_antitone hν hr).trans (axial_upper hν r))

/-- There is no volume cutoff on the state, only on the two test cubes. -/
theorem exists_separated (hν : IsFreeBoundaryState β ν)
    (hε : 0 < ε) (hC : 1 ≤ C) :
    ∃ M : ℕ, 0 < M ∧ ∀ R, M ≤ R → Regular (mass ν) ε C R →
      ∃ D E : Finset Site, Separated ν M R D E :=
  exists_separated_of_position hν (axial_le_kernel hν) hε hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
