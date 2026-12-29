module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prescribed coefficient of the future budget can be achieved
at the near and the distant ends independently. The near opening
shrinks while the depth of the removed rectangle grows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat
open Reverse.Bootstrap

variable {S : Finset Sweep.Site → ℝ} {M K C ε : ℝ} {v : ℝ → ℝ}

theorem slit (hC : 0 < C) (h : Envelope.Modulus S C v) (ha : Absorbed S v)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0)) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/1024 ∧ ∃ A ≥ (0:ℝ), ∀ r > (0:ℝ),
      2 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*(κ*r)) ≤ A + ε*v r := by
  obtain ⟨κ,hκ,hκ',hu,hs⟩ := Envelope.small_height (show 0 < C/ε by positivity)
  have hh : C * √(32*κ) ≤ ε/64 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hs
    linarith only [hs]
  obtain ⟨A,hA,hp⟩ := ha.control hm one_pos
  refine ⟨κ,hκ,hκ',ε*(1+A),by positivity,fun r hr => ?_⟩
  have hb : 2*(κ*r) ≤ r/16/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hu hr.le]
  have hi := h _ (by positivity) _ (by positivity) hb
  have hr' : 0 < 8*(r/16)/5 := by positivity
  have hn := hm hr' hr (by linarith only [hr])
  have hm' : 1+(peak S (8*(r/16)/5)+v (8*(r/16)/5)) ≤ 1+A+2*v r := by
    linarith only [hn,hp _ hr']
  have heq : 2*(κ*r)/(r/16) = 32*κ :=
    (div_eq_iff (by positivity : r/16 ≠ 0)).mpr (by ring)
  rw [heq,mul_right_comm C] at hi
  have hv' := hv r hr
  have hj := hi.trans ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C*√(32*κ))).trans
    (mul_le_mul_of_nonneg_right hh (by positivity)))
  linarith only [hj,hε,mul_nonneg hε.le hA,mul_nonneg hε.le hv']

theorem depth (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hb : FiniteWeight (budget S)) (hε : 0 < ε) :
    ∃ L ≥ (1:ℝ), ∀ r > (0:ℝ), 2*r * Erase.tail S (L*r) ≤ ε * future (budget S) r := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (5/8:ℝ) < 1 by norm_num)
  refine ⟨2^n,one_le_pow₀ one_le_two,fun r hr => ?_⟩
  have hi := budget_tail hs he hk hh (show 0 < (2:ℝ)^n*r by positivity)
  have hu := hb.entry hr n
  rw [mul_comm r] at hu
  have hp := (budget_nonneg hs he hk hh r).trans (hb.le hr)
  have hv := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (4/5:ℝ)^n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith only [hn] :
    2*(5/8:ℝ)^n ≤ ε) hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.trans hu) (by positivity))
  have hz : 2 * (5/8:ℝ)^n * (4/5)^n * 2^n = 2 := by
    rw [mul_assoc 2, mul_assoc 2, ← mul_pow, ← mul_pow,
      show (5/8:ℝ)*(4/5)*2 = 1 by norm_num, one_pow, mul_one]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
