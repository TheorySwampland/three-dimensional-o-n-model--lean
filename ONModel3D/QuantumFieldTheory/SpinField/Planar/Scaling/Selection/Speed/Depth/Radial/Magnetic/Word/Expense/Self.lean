module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Support
import Mathlib.Tactic.Ring

/-! Use the empty exterior record to identify the clipped conditional forecast in its own reporting shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Finset WordJet TreeJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k : ℕ} {γ δ η M H : ℝ}
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def empty (Ω : Type) : Kernel Ω Unit where
  prob _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := Fintype.sum_unique _

theorem empty_uses {S : Finset Site} {A : Type} [Fintype A] (D : Set Site) :
    (empty (↥S → A)).Uses D := fun _ _ _ => rfl

theorem self_difference (f : I → Direction) (o : Y) :
    fiber Q P T f o - entry Q T (Q.predict T P k γ δ f) o =
    ∑ i, Q.discrepancy T P (empty Ω) k γ δ (o,i,()) * f i := by
  have hh (i : I) :
      Q.discrepancy T P (empty Ω) k γ δ (o,i,()) =
      C (Q.charge (T.join P) (o,i)) * Q.tilt (T.join P) (o,i) -
        C (Q.charge T o * Q.conditional T P o i) * Q.tilt T o *
          Q.adjustment T P k γ δ o i := by
    simp only [Model.discrepancy,gap,Model.independent,Model.conditional,
      Model.adjustment,Model.charge,Model.tilt,joint,Kernel.join,empty,mul_one,mul_div_assoc]
  simp only [fiber,entry,Model.predict,mul_sum,← sum_sub_distrib,hh]
  exact sum_congr rfl fun _ _ => by rw [map_mul]; ring

variable {Q T P}

theorem self_error (ha : Q.Accurate T P (empty Ω) k γ δ η)
    {f : I → Direction} (hf : ∀ i, testNorm k γ (f i) ≤ M) (hM : 0 ≤ M) :
    (∑ o, testNorm k γ
      (fiber Q P T f o - entry Q T (Q.predict T P k γ δ f) o)) ≤ η*M := by
  simp only [self_difference]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hM)
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,sum_mul]
  refine sum_le_sum fun o _ => (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
  exact (map_mul_le_mul ..).trans
    (mul_le_mul_of_nonneg_left (hf i) (apply_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
