module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Forest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Charge the innermost merge of a nonempty chain to its endpoint.
All remaining marks retain the decay, with a single reserve for the
fine scale errors of the whole drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Network.Diagram Network.Diagram.Forest
open Finset

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {v w : Branch s → ℝ} {T C r D z : ℝ} {q : ℝ}

/-- The two functions are weak and uniform sizes of the branch outputs.
The mixed sequence is measured after a perturbed prefix followed by an
unchanged suffix. The merge, including its possible first mark, is paid
once by the endpoint constant. -/
structure Split (A B : ℝ) (x : Data s) (q r T C D η z : ℝ) where
  weak : Branch s → ℝ
  strong : Branch s → ℝ
  weak_pos : ∀ i, 0 ≤ weak i
  strong_pos : ∀ i, 0 ≤ strong i
  uniform : ∀ i, strong i ≤ bill A B x T C (3*D) strong i
  chain : ∀ i, ∃ W, Segment q r D (r * bill A B x T C 1 weak i)
    (bill A B x T C 1 strong i) η (Forest.length i - 1) W ∧
    weak i ≤ W (Forest.length i - 1) 0
  root : z ≤ total A B x T C weak + η * total A B x T C strong

theorem bill_power (x : Data s) (A B T C p : ℝ) (v : Branch s → ℝ) (i : Branch s) :
    bill A B x T C p v i = p ^ Forest.length i * bill A B x T C 1 v i := by
  simp only [bill,one_pow]
  ring

theorem Split.estimate (h : Split A B x q r T C D η z)
    (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hT : 1 ≤ T) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hq : 0 ≤ q) (hr : q ≤ r) (hr' : r ≤ 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hpaid : θ*(3*D) ≤ r)
    (hη : 0 ≤ η) (hη' : η ≤ θ^marks s) :
    z ≤ (T+T) * ((C * (T+T)) ^ endpoints s * r ^ marks s) := by
  have ht := zero_le_one.trans hT
  have hc := zero_le_one.trans hC
  have hd : 1 ≤ 3*D := by linarith only [hD]
  refine forest hx hA hB hT hC (zero_le_one.trans hd) hθ hθ' hpaid hη' h.weak_pos h.strong_pos
    (fun i => ?_) h.uniform h.root
  obtain ⟨W,hs,hw⟩ := h.chain i
  have hy := bill_nonneg ht hc zero_le_one h.strong_pos A B x i
  have hv := bill_nonneg ht hc zero_le_one h.weak_pos A B x i
  refine hw.trans ((hs.output hq hr hr' hD hη hy).trans ?_)
  rw [bill_power x A B T C r,bill_power x A B T C (3*D)]
  rw [← mul_assoc _ r,← pow_succ,mul_assoc η]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (hq.trans hr) hr' (by omega)) hv)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd (Nat.sub_le _ _)) hy) hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
