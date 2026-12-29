module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu.Mixed

/-! All terminal charges share one budget. Replacing the integer half scale by the real half costs a factor of at most two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (clock window)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal Classical

open NonGaussian.Long.Cone.Order
open NonGaussian.Long.Cone.Calm (cellMax measurable_cellMax)
open Prediction (observedSites)
open Relative (block)


open Power (moments mixed)
open NonGaussian.Long.Cone.Calm (ballClock)
open Current.Twist.Row.Aperture.Chosen (ends)

private theorem precision (n : ℕ) :
    1/((2:ℝ)^(n/2)) ≤ 2 * ((2:ℝ)^n)^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ',
    ← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hh : (n:ℝ) < 2*↑(n/2:ℕ)+2 := by exact_mod_cast (show n < 2*(n/2)+2 by omega)
  push_cast
  linarith

theorem funds (h : Bounds) (m : ℕ) :
    ∃ B > (0:ℝ), ∀ (τ : Length.Band) (v N : ℕ), 0 < v → 2^v ≤ N →
      (2:ℝ)^v * Thermal.m τ ≤ 1 → Funds τ v N m B := by
  obtain ⟨C,hC,h₁⟩ := moments h 1
  obtain ⟨D,hD,h₂⟩ := moments h 2
  obtain ⟨E,hE,h₃⟩ := moments h 3
  obtain ⟨F,hF,h₄⟩ := mixed h 1
  obtain ⟨H,hH,h₅⟩ := mixed h (m+2)
  have hm := countCost_pos m
  let B := C+D+E+F+countCost m*(2*H)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,fun τ v N hv hN ht => ?_⟩
  have hh := covered hv hN
  let x := clock (XY.freeState τ) v
  have hx : 0 < x := Clock.clock_pos τ v
  have enlarge (p : ℕ) {A : ℝ} (ha : A ≤ B)
      {X : Reading ↥(box N)}
      (he : Delay.whole τ v N X ≤ ENNReal.ofReal (A * x^p)) :
      Delay.whole τ v N X ≤ ENNReal.ofReal (B * x^p) :=
    he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (pow_nonneg hx.le _)))
  have hu := mul_pos hm (mul_pos zero_lt_two hH)
  have hq := disk_time τ (enlarge 2 (show D ≤ B by unfold B; linarith only [hC,hE,hF,hu])
    (h₂ τ v ht N hN (corner v) hh))
  refine ⟨hb,?_,?_,?_,price_ball τ hq,?_,?_⟩
  · exact price_one τ (disk_time τ (enlarge 1 (show C ≤ B by unfold B; linarith only [hD,hE,hF,hu])
      (h₁ τ v ht N hN (corner v) hh)))
  · exact price_third τ (repeat_moment τ 3 (disk_time τ
      (enlarge 3 (show E ≤ B by unfold B; linarith only [hC,hD,hF,hu])
        (h₃ τ v ht N hN (corner v) hh))))
  · simpa only [sq] using! repeat_moment τ 2 hq
  · intro i n he
    refine price_axis τ (mix_time τ ((h₄ τ v ht N hN i n he (corner v) hh).trans
      (ENNReal.ofReal_le_ofReal ?_)))
    refine (div_le_self (show 0 ≤ F * x^2 by positivity) (one_le_pow₀ one_le_two)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (show F ≤ B by unfold B; linarith only [hC,hD,hE,hu])
      (sq_nonneg _)
  intro i n he
  have hv' : H * x^(m+2+1) / (2:ℝ)^(n/2) ≤
      (2*H) * x^(m+3) * ((2:ℝ)^n)^(-(1/2:ℝ)) := by
    refine le_trans (le_of_eq (mul_one_div _ _).symm)
      ((mul_le_mul_of_nonneg_left (precision n) (by positivity)).trans_eq ?_)
    ring
  have hz := price_cross (m := m) τ (mix_time τ
    ((h₅ τ v ht N hN i n he (corner v) hh).trans (ENNReal.ofReal_le_ofReal hv')))
  refine hz.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hB : countCost m * (2*H) ≤ B := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (pow_nonneg hx.le _))
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
