module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! After summation every term is charged to a determinant, the original variation, or a moment on an actual marginal. The radius of the test remains one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def error (z : Y × I × J) :=
  Q.tilt (joint T P V) z * Q.tilt T z.1 -
    Q.tilt (T.join V) (z.1,z.2.2) * Q.tilt (T.join P) (z.1,z.2.1)

def square (k : ℕ) :=
  ∑ z, Q.charge (joint T P V) z * testNorm k 1 (error Q T P V z)^2

def component (i : ℕ) :=
  ∑ z, Q.charge (joint T P V) z * |coeff i (error Q T P V z)|^2

theorem square_le (k : ℕ) :
    square Q T P V k ≤ (k+1:ℝ) * ∑ i ∈ range (k+1), component Q T P V i := by
  unfold square component
  rw [sum_comm (s := range (k+1)),mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (determinant_square ..) (Q.charge_nonneg ..)

set_option maxHeartbeats 1200000 in
theorem estimate (ht : ∀ o, 0 < Q.charge T o)
    (k : ℕ) (e : Y → Direction) (f : I → Direction) (g : J → Direction)
    {R : ℝ} (hR : 0 < R) :
    testNorm k 1 (difference Q T e (report P f) (report V g)) ≤
      R * (square Q T P V k + Q.variation T P V) +
        (R⁻¹ * (2 * (k+1:ℝ)^2)) * (2 * ledger Q T P V k e f g) := by
  rw [identity,← both Q T P V ht,Model.variation,square,← sum_add_distrib,
    mul_sum,mul_sum,← sum_add_distrib]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun z _ => ?_)
  rw [error,mul_comm (Q.tilt (T.join V) _)]
  exact point (Q.charge_nonneg ..) (Q.independent_nonneg ..) hR (Q.density_zero _) k _ _ _ _ _ _

theorem component_eq {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {m t H : ℕ} {u : Site}
    {K : Reference.Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A}
    {S : Finset Site} (a : Meet.Erase.inputs K (Survey.ring u H) t ⊆ S)
    (hb : Baseline U s n) (x : X) (P : Kernel (↥S → A) I) (V : Kernel (↥S → A) J)
    (i : ℕ) :
    component (table hb S x) (channel K a) P V i =
      Survey.determinant K a P.prob V.prob U s n x i 2 := by
  simp only [component,error,Survey.determinant,Fintype.sum_prod_type,Model.charge,
    Model.tilt,joint,Kernel.join,channel,table_mass,table_density]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
