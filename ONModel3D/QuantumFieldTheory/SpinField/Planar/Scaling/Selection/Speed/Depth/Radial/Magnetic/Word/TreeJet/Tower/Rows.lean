module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tensor independent private readings conditionally on a common letter cylinder and retain both their real and formal marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def Kernel.join (P : Kernel Ω I) (V : Kernel Ω J) : Kernel Ω (I × J) where
  prob x z := P.prob x z.1 * V.prob x z.2
  nonneg x z := mul_nonneg (P.nonneg ..) (V.nonneg ..)
  total x := by simp only [Fintype.sum_prod_type,← mul_sum,V.total,mul_one,P.total]

namespace Model

theorem charge_total : ∑ i, Q.charge P i = 1 := by
  simp only [charge,mass]
  rw [sum_comm]
  simp only [← mul_sum,P.total,mul_one,base,Q.total]

theorem mass_zero {F : Ω → ℝ} (h : ∀ x, 0 ≤ F x) (hz : Q.mass F = 0) :
    Q.raw F = 0 := by
  have hi := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun x => Q.base x * F x)
    (fun x _ => mul_nonneg (Q.positive x).le (h x))).mp hz
  have he (x : Ω) : F x = 0 :=
    (mul_eq_zero.mp (hi x (mem_univ _))).resolve_left (Q.positive x).ne'
  simp [raw,law,he]

theorem payment {F : Ω → ℝ} (h : ∀ x, 0 ≤ F x) :
    C (Q.mass F) * Q.density F = Q.raw F := by
  rw [density]
  split
  · rename_i he
    simp only [he,map_zero,zero_mul,Q.mass_zero h he]
  rename_i hn
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

end Model


namespace Model

theorem measured (f : I → Direction) :
    Q.law (report P f) = ∑ i, C (Q.charge P i)*Q.tilt P i*f i := by
  simp only [law,report,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [charge,tilt,Q.payment (fun x => P.nonneg x i)]
  simp only [raw,law,sum_mul,mul_assoc]

theorem left (i : I) :
    ∑ j, Q.charge (P.join V) (i,j) = Q.charge P i := by
  simp only [charge,mass,Kernel.join]
  rw [sum_comm]
  simp only [← mul_sum,V.total,mul_one]

theorem right (j : J) :
    ∑ i, Q.charge (P.join V) (i,j) = Q.charge V j := by
  simp only [charge,mass,Kernel.join]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul,P.total,one_mul]

end Model

omit [Fintype Ω] in
theorem report_mul (f : I → Direction) (g : J → Direction) :
    report P f * report V g = report (P.join V) (fun z => f z.1 * g z.2) := by
  funext x
  simp only [Pi.mul_apply,report,Kernel.join,Fintype.sum_prod_type,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
