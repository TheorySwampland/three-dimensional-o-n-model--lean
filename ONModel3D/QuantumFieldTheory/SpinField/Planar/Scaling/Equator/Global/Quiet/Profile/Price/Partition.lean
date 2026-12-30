module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Change
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Partition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Increasing a nonnegative longitudinal source increases its
partition function. This permits comparison of readings with
different source holes at a common normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction.WallGate Stress.Fixed.Gap Stress.Fixed.Gap.Screen

variable {D : Finset Site} {a b : Site → ℝ}

theorem mass_zero (D : Finset Site) : mass D 0 = 1 := by
  simp [mass,weight,Positive.Exterior.signal]

theorem mass_ratio (o : ↥D) (ha : ∀ x ∉ D, a x = 0) :
    mass D a = Dose.Z (induced betaChi o D) a / Dose.Z (induced betaChi o D) 0 := by
  have hz : Shield.part D 0 = 0 := by ext x; simp [Shield.part]
  have hh := Shield.mean_ratio o (Finset.Subset.refl D) 0 ha
  rwa [Shield.mean_weight,zero_add,mass_zero,div_one,hz,zero_add] at hh

theorem mass_mono (o : ↥D) (ha : ∀ x ∉ D, a x = 0) (hb : ∀ x ∉ D, b x = 0)
    (h : 0 ≤ a) (he : a ≤ b) : mass D a ≤ mass D b := by
  rw [mass_ratio o ha,mass_ratio o hb]
  have hp := XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le D D
  exact div_le_div_of_nonneg_right (Dose.Z_mono (first o) (last o) hp h he)
    (Dose.Z_pos (first o) (last o) (XY.freeCoupling betaChi D D) 0).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
