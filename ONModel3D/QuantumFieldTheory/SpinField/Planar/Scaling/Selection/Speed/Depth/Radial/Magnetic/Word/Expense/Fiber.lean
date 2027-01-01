module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Close
import Mathlib.Tactic.Ring

/-! Compute the marked numerator on each exterior atom and estimate the entire sum of absolute errors before testing it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Finset WordJet TreeJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k : ℕ} {γ δ η M H : ℝ}
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def entry (Q : Model Ω) (V : Kernel Ω J) (v : J → Direction) (j : J) :=
  C (Q.charge V j) * Q.tilt V j * v j

def fiber (Q : Model Ω) (P : Kernel Ω I) (V : Kernel Ω J) (f : I → Direction) (j : J) :=
  ∑ i, C (Q.charge (V.join P) (j,i)) * Q.tilt (V.join P) (j,i) * f i

theorem tested (f : I → Direction) (g : J → Direction) :
    Q.law (report P f * report V g) = ∑ j, fiber Q P V f j * g j := by
  rw [mul_comm,report_mul,Q.measured,Fintype.sum_prod_type]
  simp only [fiber,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem scored (f g : J → Direction) :
    Q.law (report V (f*g)) = ∑ j, entry Q V f j * g j := by
  rw [Q.measured]
  simp only [entry,Pi.mul_apply,mul_assoc]

theorem test_difference {F G : J → Direction} {g : J → Direction}
    (hg : ∀ j, testNorm k γ (g j) ≤ M) (hM : 0 ≤ M)
    (he : (∑ j, testNorm k γ (F j-G j)) ≤ H) :
    testNorm k γ ((∑ j, F j*g j) - ∑ j, G j*g j) ≤ H*M := by
  rw [← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right he hM))
  rw [sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← sub_mul]
    exact (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_left (hg j) (apply_nonneg _ _))

theorem isolate (f : I → Direction) (j : J) :
    Q.law (report P f * report V (fun a => if a = j then 1 else 0)) = fiber Q P V f j := by
  rw [tested]
  simp

theorem fiber_difference (f : I → Direction) (j : J) :
    fiber Q P V f j - fiber Q T V (Q.predict T P k γ δ f) j =
    ∑ o, ∑ i, Q.discrepancy T P V k γ δ (o,i,j) * f i := by
  rw [← isolate,← isolate,Q.identity]
  simp only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

variable {Q T P V}

theorem outside_error (ha : Q.Accurate T P V k γ δ η)
    {f : I → Direction} (hf : ∀ i, testNorm k γ (f i) ≤ M) (hM : 0 ≤ M) :
    (∑ j, testNorm k γ
      (fiber Q P V f j - fiber Q T V (Q.predict T P k γ δ f) j)) ≤ η*M := by
  simp only [fiber_difference]
  have hh : (∑ j, testNorm k γ (∑ o, ∑ i,
      Q.discrepancy T P V k γ δ (o,i,j) * f i)) ≤
      ∑ j, ∑ o, ∑ i, testNorm k γ (Q.discrepancy T P V k γ δ (o,i,j) * f i) :=
    sum_le_sum fun j _ => (map_sum_le_sum ..).trans (sum_le_sum fun o _ => map_sum_le_sum ..)
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha hM))
  simp only [Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  exact sum_le_sum fun j _ => (map_mul_le_mul ..).trans
    (mul_le_mul_of_nonneg_left (hf i) (apply_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
