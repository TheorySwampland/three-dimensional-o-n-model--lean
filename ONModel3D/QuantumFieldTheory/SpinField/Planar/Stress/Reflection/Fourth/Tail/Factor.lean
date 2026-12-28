module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Factor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Factor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A linear bound on the loss of an angular partition function

The normalized modulus is a product of factors with values in the unit
interval. Its loss is bounded by the sum of the individual losses.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction Construction.WallGate
open WallGate.Angle WallGate.Hole Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

def loss (x : ℝ) := 1 - Real.exp (-x)

theorem loss_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ loss x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

theorem loss_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loss (x + y) ≤ loss x + loss y := by
  have h := mul_nonneg (loss_nonneg hx) (loss_nonneg hy)
  unfold loss at *
  rw [neg_add, Real.exp_add]
  linarith only [h]

theorem loss_mul_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    loss (n * x) ≤ n * loss x := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (loss_add (by positivity) hx).trans (add_le_add ih le_rfl)

theorem loss_sum {ι : Type} {S : Finset ι} {g : ι → ℝ} {d : ι → ℤ}
    (hd : ∀ i ∈ S, 0 ≤ d i) (hg : ∀ i ∈ S, 0 ≤ g i) :
    loss (∑ i ∈ S, (d i : ℝ) * g i) ≤ ∑ i ∈ S, (d i : ℝ) * loss (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [loss]
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at hd hg
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have ht : loss ((d i : ℝ) * g i) ≤ (d i : ℝ) * loss (g i) := by
      have he : ((d i).toNat : ℝ) = (d i : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hd.1)
      simpa only [he] using loss_mul_nat hg.1 (d i).toNat
    exact (loss_add (mul_nonneg (by exact_mod_cast hd.1) hg.1) (Finset.sum_nonneg
      fun j hj => mul_nonneg (by exact_mod_cast hd.2 j hj) (hg.2 j hj))).trans
      (add_le_add ht (ih hd.2 hg.2))

def factor (R : ℝ) (a : ℂ) (x : ℝ) :=
  log ‖Complex.canonicalFactor R a x‖ - log ‖Complex.canonicalFactor R a 0‖

variable {R a x y : ℝ}

theorem factor_lower (ha : 1 ≤ a) (hR : a < R) (hx : x ∈ Ico (0 : ℝ) 1) :
    (R ^ 2 - a ^ 2) / (R ^ 2 * a) * x ≤ factor R a x := by
  simpa only [Complex.ofReal_zero, mul_zero, sub_zero, factor] using
    factor_tangent ha hR (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩) hx

theorem factor_loss (ha : 1 ≤ a) (hR : a < R) (hx : x ∈ Ico (0 : ℝ) 1) :
    loss (factor R a x) = (R ^ 2 - a ^ 2) * x / (a * (R ^ 2 - a * x)) := by
  have ha' := zero_lt_one.trans_le ha
  have hR' := ha'.trans hR
  have hx' : 0 < a - x := sub_pos.mpr (hx.2.trans_le ha)
  have hz : 0 < R ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hR)
  have hu : 0 < R ^ 2 - a * x := by nlinarith only [hz, mul_pos ha' hx']
  have he := factor_abs ha hR (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at he
  rw [loss, factor, factor_abs ha hR hx, he, neg_sub, ← log_div (by positivity)
    (by positivity), exp_log (by positivity)]
  field_simp
  ring

theorem factor_price (ha : 1 ≤ a) (hR : a < R) (hx : x ∈ Ico (0 : ℝ) 1) :
    (1 - R⁻¹) * loss (factor R a x) ≤ (R ^ 2 - a ^ 2) / (R ^ 2 * a) * x := by
  have ha' := zero_lt_one.trans_le ha
  have hR' := ha'.trans hR
  have hx' := mul_le_of_le_one_right ha'.le hx.2.le
  have hz : 0 < R ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hR)
  have hu : 0 < R ^ 2 - a * x := by nlinarith only [hz, ha, hx']
  have hh : 1 - R⁻¹ ≤ (R ^ 2 - a * x) / R ^ 2 := by
    rw [le_div_iff₀ (by positivity), sub_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ hR'.ne',
      one_mul]
    exact sub_le_sub_left (hx'.trans hR.le) _
  rw [factor_loss ha hR hx]
  refine (mul_le_mul_of_nonneg_right hh (div_nonneg (mul_nonneg hz.le hx.1)
    (mul_nonneg ha'.le hu.le))).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
