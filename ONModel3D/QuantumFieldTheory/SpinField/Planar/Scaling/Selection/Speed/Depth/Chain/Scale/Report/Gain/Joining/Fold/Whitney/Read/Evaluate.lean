module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read each test function separately from the joint table. The omitted terms of the product have one higher degree than the truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

variable {Ω : Type} [Fintype Ω] [Fintype I]
    {Q Q' : Model Ω} {P : Kernel Ω I}
    {f g : I → Direction} {a b : I → ℝ}

def loss (k : ℕ) (R : ℝ) := ((k:ℝ)+1)*3*(R⁻¹)^(k+1)

theorem evaluate (hR : 1 ≤ R) (hq : Q.Faithful P k (t*R) δ η)
    (hd : δ ≤ 1) (he : η ≤ 1) (hf : ∀ i, testNorm k (t*R) (f i) ≤ B) :
    |value k t (Q.law (report P f)) - row Q P k t (fun i => value k t (f i))| ≤
      loss k R*B := by
  let d := fun i => C (Q.charge P i)*Q.tilt P i
  have hh := entries hq hd he
  have hB : 0 ≤ B := by
    by_contra! hn
    have h₀ : ∑ i, Q.charge P i = 0 := sum_eq_zero fun i _ =>
      (hn.not_ge ((apply_nonneg ..).trans (hf i))).elim
    exact one_ne_zero ((Q.charge_total P).symm.trans h₀)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) (k+1))) hB
  rw [row,Q.measured,Q.measured,Read.sum,Read.sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm _ (C (value _ _ _)),scalar,mul_comm (value _ _ (f i)),abs_sub_comm]
  refine (product hR k t (d i) (f i)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf i) (apply_nonneg ..))
    (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) (k+1))).trans_eq (by ring)

theorem row_test (hR : 1 ≤ R) (hq : Q.Faithful P k (t*R) δ η)
    (hd : δ ≤ 1) (he : η ≤ 1)
    (hf : ∀ i, testNorm k (t*R) (f i) ≤ B) (ha : ∀ i, |a i| ≤ 1) :
    |value k t (Q.law (report P (f*(fun i => C (a i))))) -
      row Q P k t ((fun i => value k t (f i))*a)| ≤ loss k R*B := by
  have hh (i) : testNorm k (t*R) ((f*(fun i => C (a i))) i) ≤ B := by
    rw [Pi.mul_apply,mul_comm (f i),test_scale]
    exact (mul_le_mul (ha i) (hf i) (apply_nonneg ..) zero_le_one).trans_eq (one_mul _)
  have ht : (fun i => value k t ((f*(fun i => C (a i))) i)) =
      (fun i => value k t (f i))*a := by
    funext i
    rw [Pi.mul_apply,Pi.mul_apply,mul_comm (f i),scalar,mul_comm]
  exact ht ▸ evaluate hR hq hd he hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
