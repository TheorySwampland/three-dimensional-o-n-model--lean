module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Visit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Arm
import Mathlib.Tactic.Linarith

/-! The terminal mass record supplies the last dyadic jump. The far
single-arm estimate then controls every earlier visit, including the
unit radius, without a smallness condition on the fourth-moment gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold
open StatisticalMechanics.PhaseDiagram.Decay.Planar (local_step)

theorem arm {ν : State} {P : Site → ℝ} {p : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hp : 1 < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, IsRecord (mass ν) p j → ∀ i ≤ j,
      ArmLoss.pointLog P i - ArmLoss.pointLog P j ≤ D + (4-p) * ((j : ℝ) - i) := by
  obtain ⟨A,hA,_,hfar,_⟩ := local_step hν hP zero_lt_one
  obtain ⟨B,hB,hend⟩ := Threshold.compare hν zero_lt_one
  refine ⟨A+B,add_nonneg hA hB,fun j hj i hij => ?_⟩
  rcases hij.eq_or_lt with rfl | hij
  · simpa using add_nonneg hA hB
  unfold mass at hj
  have hg := ArmLoss.good_of_record hj (Nat.zero_le i |>.trans_lt hij) hp.le
  have h₁ := hfar i j hij hg
  have h₂ := hend P j hg
  rw [Qualification.visitLog_eq_point hν hP.pos] at h₁ h₂
  linarith only [h₁,h₂,hj i hij.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
