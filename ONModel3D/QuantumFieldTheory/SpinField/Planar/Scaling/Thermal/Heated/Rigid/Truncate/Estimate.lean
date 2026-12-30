module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Bound

/-! A higher prediction on the larger wall is bounded by the initial first moment and a small multiple of the initial higher prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)

open Detect.Displacement.Posterior (normMoment)

/-- The exponent 95/32 is strictly above 47/16. The coefficient can be prescribed
before fixing the ratio of the two wall radii. -/
theorem estimate {d : ℝ} (hd : 0 < d) :
    ∃ b K : ℕ, ∃ M : ℝ, 2 ≤ b ∧ 16 ≤ K ∧ 0 < M ∧
      ∀ β ν, Row β ν → ∀ r : ℕ, b ≤ r → ∀ X : Observable, Continuous X →
        DependsOn X (box r : Set Site) →
        high β 128 X (K*r) ≤ M * prediction β X r + (d * (K:ℝ)^(-(95/32:ℝ))) * high β 128 X r := by
  obtain ⟨b,K,M,hb,hK,hM,h⟩ := Moment.bound hd
  refine ⟨b,K,M,hb,hK,hM,?_⟩
  intro β ν hν r hr X hX hx
  let Y := gibbsAverage β (box (r-1)) X
  have hY : Continuous Y := continuous_update _ hX
  have hy : DependsOn Y (box r : Set Site) :=
    (Detect.wall_dependsOn (by omega : 0 < r) hX.measurable hx).mono
      (Finset.coe_subset.mpr Finset.sdiff_subset)
  have h₁ : normMoment β r 1 Y = prediction β X r := by
    simp only [normMoment,pow_one,Y,Detect.prediction]
  have h₂ : normMoment β r 128 Y = high β 128 X r ^ 128 := by
    rw [high_pow β (by decide : 0 < 128)]
    rfl
  have hs : r ≤ K*r := Nat.le_mul_of_pos_left _ (by omega)
  have he : high β 128 Y (K*r) = high β 128 X (K*r) := by
    unfold high Y
    rw [Detect.gibbsAverage_tower (Cut.box_subset (Nat.sub_le_sub_right hs 1)) (.of_continuous hX)]
  rw [← h₁,← he]
  exact h β ν hν r hr Y hY hy _ (high_nonneg ..) h₂.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate
