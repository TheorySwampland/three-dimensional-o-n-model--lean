module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Combining the loss of one initial mark with the old summable arm estimate gives an explicit geometric rate for each pair of end words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Slot Mark

variable {κ : Type} {F : Frame κ} {o : F.Tables} (t : Gain F o) {η : Wide}
    {u γ C : ℝ} {w O : Family}

def rate := (1/4:ℝ) / (t.a * F.ratio.val^3)

def cost (η : Wide) (C : ℝ) (O w : Family) :=
  t.a * C * allowance F η O * (max 1 F.cost * Real.exp 2) * price F η.val w

theorem cost_nonneg (η : Wide) (hC : 0 ≤ C) (O w : Family) : 0 ≤ t.cost η C O w :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans t.one) hC)
    (allowance_pos _ _ _).le) (mul_nonneg (le_max_of_le_left zero_le_one) (Real.exp_pos _).le))
    (price_pos _ _ _).le

theorem rate_pos : 0 < t.rate :=
  div_pos (by norm_num) (mul_pos (zero_lt_one.trans_le t.one) (pow_pos F.ratio.property _))

theorem arm_bound (h : Room F u η γ) (hw : ValidLocal F u w) (O : Family) (n : ℕ)
    (x : Table.Map F.Tone) (hx : max 1 ‖F.put t.sheet η.width x‖ ≤ C) :
    |t.actual η x (join O (Slot.arm F n w))| ≤ t.cost η C O w * t.rate^n := by
  let V := join O (Slot.arm F n w)
  have ha := zero_lt_one.trans_le t.one
  have hC := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hB := pow_pos F.ratio.property 3
  have hO := allowance_pos F η O
  have hl := t.value_bound η x V
  have hj := joined_load h.fit.one h.upper (valid_arm h.fit h.upper hw h.lower n) η O
  have he := hl.trans (mul_le_mul hx hj (load_pos F.ratio.property F.cost_pos η.val V).le hC.le)
  have hp := price_arm h.fit h.upper hw η.nonneg h.width hB.le le_rfl n
  have hk : (F.ratio.val^3)^n * price F η.val (Slot.arm F n w) ≤
      max 1 F.cost * Real.exp 2 * (1/4)^n * price F η.val w := by
    apply le_of_mul_le_mul_left _ hB
    rw [pow_succ'] at hp
    rw [← mul_assoc]
    exact hp.trans_eq (by ring)
  have hs : t.a^n * |t.actual η x V| ≤
      t.a * (C * (allowance F η O * price F η.val (Slot.arm F n w))) := by
    have ht := pow_le_pow_right₀ t.one (arm_height F O w n)
    rw [pow_succ'] at ht
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
      ((le_of_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left he ha.le))
  rw [rate,div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos (mul_pos ha hB) _),mul_pow]
  calc
    _ = (F.ratio.val^3)^n * (t.a^n * |t.actual η x V|) := by unfold V; ring
    _ ≤ (F.ratio.val^3)^n *
        (t.a * (C * (allowance F η O * price F η.val (Slot.arm F n w)))) :=
      mul_le_mul_of_nonneg_left hs (pow_pos hB _).le
    _ = t.a * C * allowance F η O *
        ((F.ratio.val^3)^n * price F η.val (Slot.arm F n w)) := by ring
    _ ≤ t.a * C * allowance F η O *
        (max 1 F.cost * Real.exp 2 * (1/4)^n * price F η.val w) :=
      mul_le_mul_of_nonneg_left hk (mul_pos (mul_pos ha hC) hO).le
    _ = _ := by unfold cost; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
