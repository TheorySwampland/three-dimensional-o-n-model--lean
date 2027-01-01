module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Scale

/-! Removing the scalar leaves all full-domain charged means unchanged where the new partition is nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)

open MeasureTheory

variable (p : Factor) {z : ℂ}

theorem partition (t : ℂ) :
    (tilt Z p).partition t = effective Z p t * Z.partition t := by
  simp only [Tilt.partition,scan,raw,integral_const_mul]
  rfl

theorem nonzero (h : (tilt Z p).partition z ≠ 0) : Z.partition z ≠ 0 := by
  rw [partition] at h
  exact right_ne_zero_of_mul h

theorem pay (h : (tilt Z p).partition z ≠ 0) (w : Site → A) :
    (tilt Z p).pay ∅ w z = Z.pay ∅ w z := by
  rw [partition] at h
  rw [Tilt.pay,Tilt.pay,raw,partition,mul_div_mul_left _ _ (left_ne_zero_of_mul h)]

theorem mean (h : (tilt Z p).partition z ≠ 0) (F : Test A) :
    (tilt Z p).mean ∅ F z = Z.mean ∅ F z := by
  simp only [Tilt.mean,scan,pay Z p h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
