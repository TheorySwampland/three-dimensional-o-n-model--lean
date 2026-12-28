module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Point
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Environment
import Mathlib.Tactic.Ring

/-! Absorb the initial squared radii in the couplings. The path up to its
first visit to the terminal vertex retains one factor per endpoint and
one squared radius at the marked site, including coincident labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian Bridge Sector
open Chain.Signed (environment environment_residual)
open StatisticalMechanics.PhaseDiagram.XY.Current (ratePower_single)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : Bridge.Graph V E) {Q : V → ℝ}

theorem environment_response (hq : 0 ≤ Q) (x b : V) :
    response G Q x b = Real.sqrt (Q x) * Real.sqrt (Q b) *
      response (environment G Q) 1 x b := by
  have h := environment_residual G (r := 1) hq (Pi.single x 1) (Pi.single b 1)
  simpa only [mul_one,residual_single,ratePower_add,ratePower_single,Function.comp_apply] using h

theorem environment_pair (hq : 0 ≤ Q) (x b i : V) :
    pairResponse G Q x b i = Real.sqrt (Q x) * Real.sqrt (Q b) * Q i *
      pairResponse (environment G Q) 1 x b i := by
  have h := environment_residual G (r := 1) hq (Pi.single b 1 + Pi.single x 1)
    (Pi.single i 1 + Pi.single i 1)
  rw [mul_one,residual_pair _ hq,residual_pair _ zero_le_one] at h
  simp only [ratePower_add,ratePower_single,Function.comp_apply,Real.mul_self_sqrt (hq i)] at h
  rw [h,mul_comm (Real.sqrt (Q b))]

theorem environment_loop (hq : 0 ≤ Q) (x b i : V) (hb : 0 < Q b) :
    (Exchange.loop G Q x b i).toReal = Real.sqrt (Q x) * Real.sqrt (Q b) * Q i *
      (Exchange.loop (environment G Q) 1 x b i).toReal := by
  have h := environment_residual G (r := 1) hq
    (Pi.single i 1 + Pi.single i 1 + Pi.single x 1)
    (Pi.single b 1 + Pi.single b 1 + Pi.single b 1)
  rw [mul_one,← Exchange.loop_eq _ hq,← Exchange.loop_eq _ zero_le_one] at h
  simp only [ratePower_add,ratePower_single,Function.comp_apply,Real.mul_self_sqrt (hq i),
    Real.mul_self_sqrt hb.le,Pi.one_apply] at h
  apply mul_left_cancel₀ (mul_pos zero_lt_two hb).ne'
  rw [h]
  ring

theorem environment_point (hq : 0 ≤ Q) (hu : Q ≤ 1) (x b i : V) (hb : 0 < Q b) :
    Weak.point G Q x b i = Real.sqrt (Q x) * Real.sqrt (Q b) * Q i *
      Weak.point (environment G Q) 1 x b i := by
  have h := Exchange.real_decompose G hq hu x b i
  rw [environment_pair G hq,environment_loop G hq _ _ _ hb,mul_div_assoc,
    Exchange.real_decompose _ zero_le_one le_rfl,mul_add] at h
  exact (add_right_cancel h).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
