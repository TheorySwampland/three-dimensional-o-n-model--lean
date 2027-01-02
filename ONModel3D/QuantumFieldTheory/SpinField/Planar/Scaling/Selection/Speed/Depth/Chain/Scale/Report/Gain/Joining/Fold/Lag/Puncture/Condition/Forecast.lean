module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fiber
import Mathlib.Tactic.Ring

/-! Use the exact conditional quotient at the terminal gate. A private report at the gate can be integrated before or after this quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def atom (T : Kernel Ω Y) (o : Y) : Ω → Direction := C ∘ (fun a => T.prob a o)

def inverse (o : Y) := C (Q.charge T o)⁻¹ * (Q.tilt T o)⁻¹

def forecast (F : Ω → Direction) (o : Y) :=
  inverse Q T o * Q.law (atom T o * F)

theorem mass (o : Y) : Q.law (atom T o) = C (Q.charge T o) * Q.tilt T o :=
  (Q.payment (fun a => T.nonneg a o)).symm

theorem cancel (o : Y) (ht : 0 < Q.charge T o) :
    Q.law (atom T o) * inverse Q T o = 1 := by
  have h : constantCoeff (Q.tilt T o) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,Model.tilt,Q.density_zero]
    exact one_ne_zero
  rw [mass,inverse,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ ht.ne',map_one,
    PowerSeries.mul_inv_cancel _ h,mul_one]

theorem project (ht : ∀ o, 0 < Q.charge T o) (e : Y → Direction) (F : Ω → Direction) :
    Q.law (report T (e * forecast Q T F)) = Q.law (report T e * F) := by
  rw [Q.measured,weighted_report]
  refine sum_congr rfl fun o _ => ?_
  rw [Pi.mul_apply,forecast,← mass]
  change Q.law (atom T o) * _ = Q.law (atom T o * F) * _
  rw [show Q.law (atom T o) * (e o * (inverse Q T o * Q.law (atom T o * F))) =
    (Q.law (atom T o) * inverse Q T o) * Q.law (atom T o * F) * e o by ring,
    cancel Q T o (ht o),one_mul]

theorem atom_fiber (f : I → Direction) (o : Y) :
    Q.law (atom T o * report P f) = Expense.fiber Q P T f o := by
  rw [← Expense.isolate,mul_comm]
  have h : report T (fun y => if y = o then 1 else 0) = atom T o := by
    funext a
    simp [report,atom]
  rw [h]

theorem forecast_report (f : I → Direction) (o : Y) :
    forecast Q T (report P f) o =
      ∑ i, C (Q.conditional T P o i) *
        (Q.tilt (T.join P) (o,i) * (Q.tilt T o)⁻¹) * f i := by
  rw [forecast,atom_fiber,inverse,Expense.fiber,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Model.conditional,div_eq_mul_inv,map_mul]
  ring

theorem forecast_mul (F : Ω → Direction) (z : Direction) (o : Y) :
    forecast Q T (fun a => F a * z) o = forecast Q T F o * z := by
  have hm : atom T o * (fun a => F a * z) = (fun a => (atom T o * F) a * z) :=
    funext fun _ => (mul_assoc ..).symm
  rw [forecast,forecast,hm,Q.law_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
