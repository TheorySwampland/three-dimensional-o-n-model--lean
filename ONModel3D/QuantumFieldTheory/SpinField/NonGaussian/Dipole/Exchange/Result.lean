module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The exchange in `large-charge/dipole.md` (3) at the free susceptibility
threshold. The full-lattice characters are arbitrary and repeated labels in
a list are counted separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Bridge.Arm
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (betaChi_pos free_at_chi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

@[simp] theorem corr_one (ν : ProbabilityMeasure (SpinConfiguration 2)) : corr ν 1 = 1 :=
  readCharge_one ν

@[simp] theorem corr_inv (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : XY.Charge Site) :
    corr ν p⁻¹ = corr ν p :=
  readCharge_inv ν p

theorem corr_le_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : XY.Charge Site) :
    corr ν p ≤ 1 :=
  (le_abs_self _).trans (abs_readCharge_le ν p)

theorem corr_nonneg (hν : IsFreeBoundaryState betaChi ν) (p : XY.Charge Site) :
    0 ≤ corr ν p := by
  rw [free_unique hν free_at_chi]
  exact (local_charge p).nonneg betaChi_pos.le

/-- Conjugation orders the sites as in the displacement `x - y`. -/
theorem corr_dipole (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    corr ν (XY.evaluation x / XY.evaluation y) = twoPoint ν (x-y) := by
  rw [← corr_inv, inv_div, free_unique hν free_at_chi]
  exact freeState_dipole betaChi_pos.le y x

/-- Both orientations of the second charge enter the Ginibre lower bound. -/
theorem corr_ginibre (hν : IsFreeBoundaryState betaChi ν) (p q : XY.Charge Site) :
    2 * corr ν p * corr ν q ≤ corr ν (p*q) + corr ν (p/q) := by
  rw [free_unique hν free_at_chi]
  exact freeState_ginibre betaChi_pos.le (local_charge p) (local_charge q)

/-- Exchange a positive leg at `a` with a labelled negative leg. -/
theorem corr_leg (hν : IsFreeBoundaryState betaChi ν) (p r : XY.Charge Site)
    (a : Site) (L T : List Site) (h : p / r = XY.evaluation a * labels L / labels T) :
    corr ν p * corr ν r ≤ legSum T (fun c =>
      corr ν (p * XY.evaluation c / XY.evaluation a) *
        corr ν (r * XY.evaluation a / XY.evaluation c)) := by
  rw [free_unique hν free_at_chi]
  exact freeState_leg betaChi_pos.le (local_charge p) (local_charge r) a L T h

/-- A strictly positive excess in the first cluster forces a crossing. -/
theorem corr_crossing (hν : IsFreeBoundaryState betaChi ν) (p r : XY.Charge Site)
    (P N R S : List Site) (h : p / r = clusters P N R S) (hn : N.length < P.length) :
    corr ν p * corr ν r ≤ legSum P (fun a => legSum R (fun c =>
      corr ν (p * XY.evaluation c / XY.evaluation a) *
        corr ν (r * XY.evaluation a / XY.evaluation c))) := by
  rw [free_unique hν free_at_chi]
  exact freeState_crossing betaChi_pos.le (local_charge p) (local_charge r) P N R S h hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
end
