module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Reference
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Control

/-! One bounded reference angle controls the same sign test on the
shrinking row. The asymptotic constant may grow with the depth of the
reference dipole, which is fixed at this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

open Mode (angle power power_pos entry entry_test signal)
open Magnify (Ready)

variable {R : Row} {G : ℝ → ℝ} {H A : Dipole} {r y z e a C M D δ : ℝ} {k : ℕ}

theorem estimate (h : Small R G H A r y z e k δ) (hf : Reference R G H A y e a k δ)
    (hc : Ready R C M) (hC : 0 < C) (hH : H.Inside)
    (hr : 1 ≤ r) (hy : r ≤ y) (hz : 0 < z) (ha : 0 < a)
    (hδ : δ ≤ a/2) (hm : R.cost G H y y ≤ D) :
    Bound R G H A r (2^k*y) z e a (power e k * (C * (C*D))) δ := by
  let x := 2^k*y
  have hy' := hr.trans hy
  have hx : y ≤ x := le_mul_of_one_le_left (zero_le_one.trans hy') (one_le_pow₀ one_le_two)
  have hp : a/2 ≤ |power e k * covariance R.field G H A y x| := by
    refine le_trans ?_ (le_abs_self _)
    unfold x
    linarith only [(abs_le.mp hf.main).1,hδ]
  refine ⟨?_,prediction_bound hc.mesh G hH hr (hy.trans hx) (half_pos ha) hz ?_⟩
  · have ht := h _ (.inl rfl)
    simp only [entry_test] at ht
    exact Mode.compare hf.main hf.next ht
  intro Y hY
  have ht := h Y (.inr hY)
  simp only [entry_test] at ht
  have hu := angle_bound hc hC G hH hy' hx hY
  have hb : |power e k * entry R G H y Y| ≤ power e k * (C * (C*D)) := by
    rw [abs_mul,abs_of_pos (power_pos e k)]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm hC.le) hC.le)) (power_pos ..).le
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
    ((Mode.cross ht).trans (add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
