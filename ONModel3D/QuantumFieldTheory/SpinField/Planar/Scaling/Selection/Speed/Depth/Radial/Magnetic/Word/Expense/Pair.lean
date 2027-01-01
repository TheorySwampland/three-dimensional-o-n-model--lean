module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two forecast errors can be divided by the physical pair. The comparison uses its actual square root, including the full marker normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Finset TreeJet WordJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {P : Kernel Ω I} {V : Kernel Ω J}
    {k n p : ℕ} {γ δ η M H X Z : ℝ} {f : I → Direction} {g : J → Direction}

theorem report_bound (hM : 0 ≤ M) (hf : ∀ i, testNorm k 1 (f i) ≤ M)
    (hp : Q.price P k 1 ≤ X) :
    testNorm k 1 (Q.law (report P f)) ≤ M * X := by
  rw [Q.measured]
  refine (map_sum_le_sum ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp hM))
  rw [Model.price,moment,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := Q.charge_nonneg P i
  rw [mul_assoc,mul_left_comm M,pow_one,mul_comm M]
  refine (scaled ..).trans ?_
  rw [abs_of_nonneg h]
  refine mul_le_mul_of_nonneg_left ((map_mul_le_mul ..).trans ?_) h
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hf i) (apply_nonneg ..)
    (add_nonneg zero_le_one (apply_nonneg ..))

theorem pair_bound (hM : 0 ≤ M) (hf : ∀ i, testNorm k 1 (f i) ≤ M)
    (hg : ∀ j, testNorm k 1 (g j) ≤ M) (hp : Q.price (P.join V) k 1 ≤ X) :
    testNorm k 1 (Q.law (report P f * report V g)) ≤ (M*M) * X := by
  rw [report_mul]
  exact report_bound (mul_nonneg hM hM) (fun _ => (map_mul_le_mul ..).trans
    (mul_le_mul (hf _) (hg _) (apply_nonneg ..) hM)) hp

theorem pair_cost (hX : 8 ≤ X) (hZ : 1 ≤ Z) (hH : 0 < H)
    (hM : 1 ≤ M) (h : M ≤ Z*H) (p : ℕ) :
    loss Z p*M + (loss Z p*(X^4*H) + (X^4*H * (X^4*H))*X) ≤ H^2 * X^10 := by
  have hx : 1 ≤ X := by linarith only [hX]
  have hz := loss_pos hZ p
  have h₁ : loss Z p * M ≤ H^2 := by
    calc
      _ ≤ loss Z p * (Z*H)^2 := mul_le_mul_of_nonneg_left
        (h.trans (le_self_pow₀ (hM.trans h) (by decide))) hz.le
      _ = loss Z p * Z^2 * H^2 := by ring
      _ ≤ H^2 := mul_le_of_le_one_left (sq_nonneg _) (loss_bound hZ p)
  have h₂ : loss Z p ≤ H := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < Z)
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hZ (by decide : 2 ≠ 0)) hz.le).trans
      ((loss_bound hZ p).trans ((hM.trans h).trans_eq (mul_comm ..)))
  have h₃ : 1 + X^4 + X^9 ≤ X^10 := by
    have h₁ : 1 ≤ X^9 := one_le_pow₀ hx
    have h₂ : X^4 ≤ X^9 := pow_le_pow_right₀ hx (by decide)
    have h₄ := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ X^9)
    linarith only [h₁,h₂,h₄]
  refine (add_le_add h₁ (add_le_add (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ X^4 * H)) le_rfl)).trans ?_
  exact (by ring : H^2+(H*(X^4*H)+(X^4*H*(X^4*H))*X) = H^2*(1+X^4+X^9)).trans_le
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))

theorem pair_density {x u v : Direction} (hX : 8 ≤ X) (hZ : 1 ≤ Z) (hH : 0 < H)
    (hM : 1 ≤ M) (h : M ≤ Z*H)
    (h₁ : testNorm k 1 (x-u) ≤ loss Z p * M)
    (h₂ : testNorm k 1 (u-v) ≤ loss Z p * (X^4*H))
    (hv : testNorm k 1 v ≤ (X^4*H * (X^4*H))*X) :
    testNorm k 1 (C ((H^2)⁻¹) * x) ≤ X^10 := by
  refine (scaled ..).trans ?_
  rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine le_trans ?_ (pair_cost hX hZ hH hM h p)
  have hu := map_add_le_add (testNorm k 1) (u-v) v
  have hx := map_add_le_add (testNorm k 1) (x-u) u
  rw [sub_add_cancel] at hu hx
  exact hx.trans (add_le_add h₁ (hu.trans (add_le_add h₂ hv)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
