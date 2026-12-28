module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Many
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail

/-! Choose one single-end power for both the crossing estimate and
the collar tail. The resulting six-pair exponent exceeds three
uniformly in the annulus and in its containing volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open Stress.Fixed.Gap Stress.Fixed.Construction.WallGate

variable {σ C K : ℝ}

theorem JointAll.strict (h : JointAll) (hp : Thin.PowerOne σ C K)
    (hσ : 1 / 2 < σ) (hC : 0 ≤ C) : BoundAll (σ*6) := by
  obtain ⟨P,hP,ht⟩ := Arm.Tail.collarTail_of_power (by linarith : 0 < σ) hC hp
  exact boundAll hp hσ hC h ht hP.le

theorem Joint.strict (h : Joint) (hp : Thin.PowerOne σ C K)
    (hσ : 1 / 2 < σ) (hC : 0 ≤ C) : BandBound (σ*6) := by
  obtain ⟨P,hP,ht⟩ := Arm.Tail.collarTail_of_power (by linarith : 0 < σ) hC hp
  exact bandBound hp hσ hC h ht.basic hP.le

theorem JointAll.of_twist (h : JointAll) (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 3 < a ∧ BoundAll a := by
  obtain ⟨σ,C,K,hσ,hC,_,hp,_⟩ := Thin.power ht
  exact ⟨σ*6,by linarith,h.strict hp hσ hC.le⟩

theorem Joint.of_twist (h : Joint) (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 3 < a ∧ BandBound a := by
  obtain ⟨σ,C,K,hσ,hC,_,hp,_⟩ := Thin.power ht
  exact ⟨σ*6,by linarith,h.strict hp hσ hC.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
