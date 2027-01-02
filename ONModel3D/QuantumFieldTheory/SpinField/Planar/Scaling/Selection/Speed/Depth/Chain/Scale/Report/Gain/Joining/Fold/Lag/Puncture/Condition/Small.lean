module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the requested accuracy only after the fixed moment and derivative costs. A single precision now works for all three possible gate weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {P : Kernel Ω I} {V : Kernel Ω J}
    {k : ℕ} {Z : ℝ}

structure Small (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)
    (k : ℕ) (Z : ℝ) : Prop where
  variation : Q.variation T P V ≤ (Z^256)⁻¹
  signed : ∀ i ≤ k, component Q T P V i ≤ (Z^256)⁻¹

private theorem balance (hZ : 64 ≤ Z) :
    Z^128 * (Z^2 * (Z^256)⁻¹ + (Z^256)⁻¹) +
      ((Z^128)⁻¹ * (2*Z^2)) * (2*(10*Z^84)) ≤ Z⁻¹ := by
  have h : 1 ≤ Z := by linarith only [hZ]
  have hp : 0 < Z := zero_lt_one.trans_le h
  have he : Z^128 * (Z^2 * (Z^256)⁻¹ + (Z^256)⁻¹) +
      ((Z^128)⁻¹ * (2*Z^2)) * (2*(10*Z^84)) =
      (Z^130 + Z^128 + 40*Z^214) / Z^256 := by field_simp; ring
  rw [he,div_le_iff₀ (by positivity),show Z⁻¹ * Z^256 = Z^255 by
    rw [show 256 = 255+1 from rfl,pow_succ,mul_comm (Z^255),inv_mul_cancel_left₀ hp.ne']]
  have hn := mul_le_mul_of_nonneg_right hZ (pow_nonneg hp.le 214)
  rw [← pow_succ'] at hn
  change 64*Z^214 ≤ Z^215 at hn
  linarith only [hn,pow_nonneg hp.le 214,
    pow_le_pow_right₀ h (by decide : 130 ≤ (214:ℕ)),
    pow_le_pow_right₀ h (by decide : 128 ≤ (214:ℕ)),
    pow_le_pow_right₀ h (by decide : 215 ≤ (255:ℕ))]

theorem Small.square_le' (h : Small Q T P V k Z) (hk : (k+1:ℝ) ≤ Z) :
    square Q T P V k ≤ Z^2 * (Z^256)⁻¹ := by
  refine (square_le ..).trans ?_
  have hm : ∑ i ∈ range (k+1), component Q T P V i ≤ (k+1:ℝ) * (Z^256)⁻¹ := by
    refine (sum_le_sum fun i hi => h.signed i (mem_range_succ_iff.mp hi)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ k+1)).trans ?_
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 2) (by positivity)

set_option maxHeartbeats 1200000 in
theorem Small.bound (h : Small Q T P V k Z) (hb : Budget Q k Z)
    (hZ : 64 ≤ Z) (hk : (k+1:ℝ) ≤ Z) (ht : ∀ o, 0 < Q.charge T o)
    {e : Y → Direction} {f : I → Direction} {g : J → Direction}
    (he : Weight Q T k Z e) (hf : moment Q P k 36 f ≤ Z^72)
    (hg : moment Q V k 36 g ≤ Z^72) :
    testNorm k 1 (difference Q T e (report P f) (report V g)) ≤ Z⁻¹ := by
  have h₀ : 1 ≤ Z := by linarith only [hZ]
  have hl := hb.ledger_le h₀ hk ht he hf hg
  refine (estimate Q T P V ht k e f g (show 0 < Z^128 by positivity)).trans
    (le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (h.square_le' hk) h.variation) (by positivity))
      ?_) (balance hZ))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl zero_le_two)
    (by positivity : 0 ≤ (Z^128)⁻¹ * (2 * (k+1:ℝ)^2))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2) zero_le_two)
    (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
