module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two masses on the same triple of reports. The product mass replaces the inner and outer observations by conditionally independent copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def joint : Kernel Ω (Y × I × J) where
  prob x z := T.prob x z.1 * P.prob x z.2.1 * V.prob x z.2.2
  nonneg x z := mul_nonneg (mul_nonneg (T.nonneg ..) (P.nonneg ..)) (V.nonneg ..)
  total x := by simp only [Fintype.sum_prod_type,← mul_sum,V.total,mul_one,P.total,T.total]

omit [Fintype Ω] in
theorem joint_mul (f : I → Direction) (g : J → Direction) :
    report P f * report V g = report (joint T P V) (fun z => f z.2.1 * g z.2.2) := by
  rw [report_mul]
  funext x
  simp only [report,Kernel.join,joint,Fintype.sum_prod_type,map_mul,mul_assoc,← mul_sum]
  rw [← sum_mul,← map_sum,T.total,map_one,one_mul]

namespace Model

def conditional (o : Y) (i : I) := Q.charge (T.join P) (o,i)/Q.charge T o

theorem conditional_nonneg (o : Y) (i : I) : 0 ≤ Q.conditional T P o i :=
  div_nonneg (Q.charge_nonneg ..) (Q.charge_nonneg ..)

theorem conditional_total (o : Y) (ho : 0 < Q.charge T o) :
    ∑ i, Q.conditional T P o i = 1 := by
  unfold conditional
  simp only [div_eq_mul_inv,← sum_mul,Q.left,mul_inv_cancel₀ ho.ne']

def independent (z : Y × I × J) :=
  Q.charge (T.join V) (z.1,z.2.2) * Q.charge (T.join P) (z.1,z.2.1) / Q.charge T z.1

theorem independent_nonneg (z : Y × I × J) : 0 ≤ Q.independent T P V z :=
  div_nonneg (mul_nonneg (Q.charge_nonneg ..) (Q.charge_nonneg ..)) (Q.charge_nonneg ..)

theorem inner (y : Y) (i : I) :
    ∑ j, Q.charge (joint T P V) (y,i,j) = Q.charge (T.join P) (y,i) :=
  Q.left (T.join P) V (y,i)

theorem outer (y : Y) (j : J) :
    ∑ i, Q.charge (joint T P V) (y,i,j) = Q.charge (T.join V) (y,j) := by
  simp only [charge,mass,joint,Kernel.join]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul,P.total,mul_one]

theorem separate (y : Y) (j : J) (hy : 0 < Q.charge T y) :
    ∑ i, Q.independent T P V (y,i,j) = Q.charge (T.join V) (y,j) := by
  simp only [independent,div_eq_mul_inv,← sum_mul,← mul_sum,Q.left]
  rw [mul_assoc,mul_inv_cancel₀ hy.ne',mul_one]

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
