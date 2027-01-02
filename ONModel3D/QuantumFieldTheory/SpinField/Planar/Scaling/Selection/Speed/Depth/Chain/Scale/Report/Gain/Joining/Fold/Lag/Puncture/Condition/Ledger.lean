module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Identity
import Mathlib.Tactic.Ring

/-! Both couplings have the same marked, exterior and shell marginals. Charge the six required moments only to those marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def moment (Q : Model Ω) (P : Kernel Ω I) (k n : ℕ) (f : I → Direction) :=
  ∑ i, Q.charge P i * testNorm k 1 (f i)^n

def ledger (k : ℕ) (e : Y → Direction) (f : I → Direction) (g : J → Direction) :=
  Q.price T k (k*12) + Q.price (T.join P) k 12 + Q.price (T.join V) k 12 +
    moment Q T k 12 e + moment Q P k 12 f + moment Q V k 12 g

def due (k : ℕ) (e : Y → Direction) (f : I → Direction) (g : J → Direction)
    (z : Y × I × J) :=
  reserve k (Q.tilt T z.1) (Q.tilt (T.join P) (z.1,z.2.1))
    (Q.tilt (T.join V) (z.1,z.2.2)) (e z.1) (f z.2.1) (g z.2.2)

theorem separate_left (o : Y) (i : I) (ht : 0 < Q.charge T o) :
    ∑ t, Q.independent T P V (o,i,t) = Q.charge (T.join P) (o,i) := by
  simp only [Model.independent,div_eq_mul_inv,← sum_mul,Q.left]
  rw [mul_comm (Q.charge T o),mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]

theorem integrate (p : Y × I × J → ℝ)
    (hi : ∀ o i, ∑ t, p (o,i,t) = Q.charge (T.join P) (o,i))
    (hj : ∀ o t, ∑ i, p (o,i,t) = Q.charge (T.join V) (o,t))
    (k : ℕ) (e : Y → Direction) (f : I → Direction) (g : J → Direction) :
    ∑ z, p z * due Q T P V k e f g z = ledger Q T P V k e f g := by
  have h₁ (u : Y × I → ℝ) :
      ∑ z, p z * u (z.1,z.2.1) = ∑ w, Q.charge (T.join P) w * u w := by
    simp only [Fintype.sum_prod_type,← sum_mul,hi]
  have h₂ (u : Y × J → ℝ) :
      ∑ z, p z * u (z.1,z.2.2) = ∑ w, Q.charge (T.join V) w * u w := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun o _ => ?_
    rw [sum_comm]
    simp only [← sum_mul,hj]
  have h₃ (u : Y → ℝ) : ∑ z, p z * u z.1 = ∑ o, Q.charge T o * u o := by
    rw [h₁ (fun w => u w.1)]
    simp only [Fintype.sum_prod_type,← sum_mul,Q.left]
  have h₄ (u : I → ℝ) : ∑ z, p z * u z.2.1 = ∑ i, Q.charge P i * u i := by
    rw [h₁ (fun w => u w.2),Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,Q.right]
  have h₅ (u : J → ℝ) : ∑ z, p z * u z.2.2 = ∑ t, Q.charge V t * u t := by
    rw [h₂ (fun w => u w.2),Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,Q.right]
  simp only [due,reserve,mul_add,sum_add_distrib,ledger,Model.price,TreeJet.moment,moment]
  rw [h₃ (fun o => (1+testNorm k 1 (Q.tilt T o))^(k*12)),
    h₁ (fun w => (1+testNorm k 1 (Q.tilt (T.join P) w))^12),
    h₂ (fun w => (1+testNorm k 1 (Q.tilt (T.join V) w))^12),
    h₃ (fun o => testNorm k 1 (e o)^12),h₄ (fun i => testNorm k 1 (f i)^12),
    h₅ (fun t => testNorm k 1 (g t)^12)]

theorem both (ht : ∀ o, 0 < Q.charge T o)
    (k : ℕ) (e : Y → Direction) (f : I → Direction) (g : J → Direction) :
    ∑ z, (Q.charge (joint T P V) z + Q.independent T P V z) * due Q T P V k e f g z =
      2 * ledger Q T P V k e f g := by
  simp only [add_mul,sum_add_distrib]
  rw [integrate Q T P V _ (Q.inner T P V) (Q.outer T P V),
    integrate Q T P V _ (fun o i => separate_left Q T P V o i (ht o))
      (fun o t => Q.separate T P V o t (ht o)),two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
