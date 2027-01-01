module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read each Taylor coefficient on the same odd conditional channel. The cost of the clipped correction is additive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Finset WordJet PowerSeries TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {P : Kernel Ω I} {T : Kernel Ω J}
    {a : Equiv.Perm Ω} {e : Equiv.Perm I} {d : Equiv.Perm J}
    {k : ℕ} {r δ : ℝ} {u v w z : Direction}

variable {χ M : ℝ} {f : I → Direction}

def Contracts (Q : Model Ω) (T : Kernel Ω J) (P : Kernel Ω I)
    (e : Equiv.Perm I) (χ : ℝ) : Prop :=
  ∀ g : I → ℝ, (∀ i, g (e i) = -g i) → ∀ o,
    |∑ i, Q.conditional T P o i * g i| ≤ χ * ∑ i, Q.conditional T P o i * |g i|

theorem Contracts.plain (h : Contracts Q T P e χ) (hf : Signed f k e)
    (r : ℝ) (o : J) :
    testNorm k r (Q.plain T P f o) ≤
      χ * ∑ i, Q.conditional T P o i * testNorm k r (f i) := by
  simp only [Model.plain,testNorm,radius_eq,realNorm_eq,map_sum,coeff_C_mul]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  have he (i : I) : coeff n (f (e i)) = -coeff n (f i) :=
    (hf i n (Nat.le_of_lt_succ (mem_range.mp hn))).trans (map_neg _ _)
  refine (mul_le_mul_of_nonneg_right (h (fun i => coeff n (f i)) he o)
    (pow_nonneg (abs_nonneg _) n)).trans_eq ?_
  simp only [mul_sum,sum_mul,mul_assoc]

theorem Contracts.predict (h : Contracts Q T P e χ) (hχ : 0 ≤ χ)
    (hf : Signed f k e) (hM : ∀ i, testNorm k r (f i) ≤ M)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (o : J) (ho : 0 < Q.charge T o) :
    testNorm k r (Q.predict T P k r δ f o) ≤ (χ+4*δ) * M := by
  have hs : (∑ i, Q.conditional T P o i * testNorm k r (f i)) ≤ M := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i)
      (Q.conditional_nonneg T P o i)).trans_eq ?_
    rw [← sum_mul,Q.conditional_total _ _ _ ho,one_mul]
  let G := Q.predict T P k r δ f o
  let H := Q.plain T P f o
  have hu := map_add_le_add (testNorm k r) (G-H) H
  rw [sub_add_cancel] at hu
  refine hu.trans ((add_le_add (Q.predict_change T P hd hd' k r f o)
    (h.plain hf r o)).trans ?_)
  rw [add_comm,← add_mul]
  exact mul_le_mul_of_nonneg_left hs (add_nonneg hχ (mul_nonneg (by norm_num) hd))

theorem Contracts.of_joint (h :
    ∀ g : I → ℝ, (∀ i, g (e i) = -g i) → ∀ o,
      |∑ i, Q.charge (T.join P) (o,i) * g i| ≤
        χ * ∑ i, Q.charge (T.join P) (o,i) * |g i|) :
    Contracts Q T P e χ := by
  intro g hg o
  simp only [Model.conditional,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul]
  have hn := inv_nonneg.mpr (Q.charge_nonneg T o)
  rw [abs_mul,abs_of_nonneg hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h g hg o) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
