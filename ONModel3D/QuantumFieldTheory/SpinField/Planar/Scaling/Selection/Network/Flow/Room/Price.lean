module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare two prices after an arbitrary bounded change of the family and the addition of a compensated chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

namespace Bill

variable {x y : Bill}

def multiplier (B C : ℝ) (k : ℕ) : ℝ :=
  (max 1 (max C C⁻¹))^k * (markPrice B^k)⁻¹

theorem multiplier_pos (hB : 0 < B) (C : ℝ) (k : ℕ) : 0 < multiplier B C k := by
  have hp := markPrice_pos hB
  unfold multiplier
  positivity

theorem item_cost (hC : 0 < C) (hl : i ≤ j + k) (hr : j ≤ i + k) :
    C^i ≤ (max 1 (max C C⁻¹))^k * C^j := by
  let U := max 1 (max C C⁻¹)
  have hu : 1 ≤ U := le_max_left _ _
  rcases le_total j i with h|h
  · have hd : C^(i-j) ≤ U^k :=
      (pow_le_pow_left₀ hC.le ((le_max_left _ _).trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ hu (by omega))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (pow_pos hC _).le)
    rw [← pow_add,Nat.sub_add_cancel h]
  have hd : C⁻¹^(j-i) ≤ U^k :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hC.le)
      ((le_max_right _ _).trans (le_max_right _ _)) _).trans (pow_le_pow_right₀ hu (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (pow_pos hC _).le)
  rw [inv_pow,le_inv_mul_iff₀ (pow_pos hC _),← pow_add,Nat.sub_add_cancel h]

theorem markPrice_small (hB : 1 ≤ B) : markPrice B ≤ 1 :=
  (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hB))
    (inv_le_one_of_one_le₀ hB))).trans (Real.exp_le_one_iff.mpr (by norm_num))

theorem Loss.amp (h : Loss k n D x y) (hB : 1 ≤ B) (hC : 0 < C) :
    x.amp B C ≤ multiplier B C k * markPrice B^n * y.amp B C := by
  have hp := markPrice_pos (zero_lt_one.trans_le hB)
  have hm : markPrice B^x.marks ≤ (markPrice B^k)⁻¹ * (markPrice B^y.marks * markPrice B^n) := by
    rw [le_inv_mul_iff₀ (pow_pos hp _),mul_comm (markPrice B^k),← pow_add,← pow_add]
    exact pow_le_pow_of_le_one hp.le (markPrice_small hB) h.gain
  unfold Bill.amp
  refine (mul_le_mul (item_cost hC h.more h.less) hm (by positivity) (by positivity)).trans_eq ?_
  unfold multiplier
  ring

def limit (B C M D : ℝ) (k : ℕ) : ℝ := M * multiplier B C k * exp (max 0 D)

theorem Loss.pay (hB : 1 ≤ B) (hC : 0 < C) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hc : |c| ≤ M*a) (h : Loss k n (D+E) x y) (he : 0 ≤ E)
    (hw : a * (markPrice B^n * exp E) ≤ 1) :
    Paid B C (limit B C M D k) c x y := by
  have hb := zero_lt_one.trans_le hB
  have hx := amp_pos hb hC x
  have hy := amp_pos hb hC y
  have h₀ := multiplier_pos hb C k
  have ht : max 0 (x.size-y.size) ≤ max 0 D + E :=
    max_le (add_nonneg (le_max_left _ _) he) (by linarith only [h.size,le_max_right 0 D])
  have hs := (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_add _ _)
  have hp := markPrice_pos hb
  unfold Paid
  refine (mul_le_mul (mul_le_mul hc (h.amp hB hC) hx.le (by positivity)) hs (Real.exp_pos _).le
    (by positivity)).trans ?_
  have hl : 0 ≤ limit B C M D k := by unfold limit; positivity
  refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg hl hy.le) hw)
  unfold limit
  exact le_of_eq (by ring)

theorem Loss.fixed (hB : 1 ≤ B) (hC : 0 < C) (hc : |c| ≤ M) (h : Loss k 0 D x y) :
    Paid B C (limit B C M D k) c x y :=
  pay hB hC ((abs_nonneg _).trans hc) zero_le_one (by rwa [mul_one])
    (by rwa [add_zero]) le_rfl (by simp)

end Bill

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
