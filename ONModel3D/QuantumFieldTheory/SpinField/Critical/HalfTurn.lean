module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.RegularSpectrum

/-! Halving a phase gives a measurable section of the doubling map.
The two lifts differ by the half-period, which increases the absolute
angle on the low-frequency half of the circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Real

def halfTurn : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

theorem halfTurn_add : halfTurn + halfTurn = 0 := by
  unfold halfTurn
  rw [← AddCircle.coe_add,add_halves,AddCircle.coe_period]

theorem angleNorm_halfTurn : angleNorm halfTurn = π := by
  rw [angleNorm,halfTurn,AddCircle.norm_half_period_eq,abs_one]
  ring

theorem angleNorm_add_halfTurn {t : UnitAddCircle} (h : angleNorm t ≤ π/2) :
    angleNorm t ≤ angleNorm (t + halfTurn) := by
  have htriangle := norm_sub_le (t + halfTurn) t
  rw [add_sub_cancel_left] at htriangle
  have hle : angleNorm halfTurn ≤ angleNorm (t + halfTurn) + angleNorm t := by
    unfold angleNorm
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left htriangle (by positivity)
  rw [angleNorm_halfTurn] at hle
  linarith

def halfPhase (t : UnitAddCircle) : UnitAddCircle :=
  (((AddCircle.measurableEquivIco 1 0 t).val / 2 : ℝ) : UnitAddCircle)

theorem measurable_halfPhase : Measurable halfPhase :=
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.subtypeVal.div_const 2)

theorem halfPhase_add (t : UnitAddCircle) : halfPhase t + halfPhase t = t := by
  unfold halfPhase
  rw [← AddCircle.coe_add,add_halves]
  exact AddCircle.coe_equivIco

theorem double_eq_zero {t : UnitAddCircle} (ht : t + t = 0) : t = 0 ∨ t = halfTurn := by
  let x := AddCircle.equivIco 1 0 t
  have he : (x.val : UnitAddCircle) = t := AddCircle.coe_equivIco
  have hx : 0 ≤ x.val ∧ x.val < 1 := by simpa only [Set.mem_Ico,zero_add] using x.property
  rw [← he,← AddCircle.coe_add,AddCircle.coe_eq_zero_iff] at ht
  obtain ⟨n,hn⟩ := ht
  rw [zsmul_eq_mul,mul_one] at hn
  have h0 : (0:ℤ) ≤ n := by exact_mod_cast (show (0:ℝ) ≤ n by linarith)
  have h2 : n < (2:ℤ) := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
  have h : n = 0 ∨ n = 1 := by omega
  rw [← he]
  rcases h with rfl | rfl
  · left
    rw [show x.val = 0 by norm_num at hn; linarith,AddCircle.coe_zero]
  · right
    rw [show x.val = 1/2 by norm_num at hn; linarith]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
