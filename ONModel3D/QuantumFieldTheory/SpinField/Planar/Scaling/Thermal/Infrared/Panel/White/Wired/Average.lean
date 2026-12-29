module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Average.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
import Mathlib.Tactic.Positivity

/-! Average two independently sampled inner labels on the wired graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open StatisticalMechanics Filter

theorem averaged (ht : Current.BoundedTwist) : ∃ A > (0:ℝ), Average A := by
  obtain ⟨A,hA,hp⟩ := Spread.uniform ht
  obtain ⟨α,C,_,_,hc,hrow⟩ := Power.rows_of_current ht
  have hC := zero_lt_one.trans_le hc
  refine ⟨9*A*C,by positivity,?_⟩
  intro β s d hs hd hm
  have hsd : 3*s ≤ d := by omega
  have hsm := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hsd)
    (Thermal.m_nonneg (Length.in_band β.property))).trans hm
  filter_upwards [eventually_ge_atTop (3*s),hp β d (by omega) hm] with N hN hn
  exact average_of_pair (hrow β β.property (3*s) hsm) hA hs hN
    (hn (3*s) (by omega) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
