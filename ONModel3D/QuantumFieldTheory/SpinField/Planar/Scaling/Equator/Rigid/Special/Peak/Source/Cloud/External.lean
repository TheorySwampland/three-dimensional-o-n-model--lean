module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The continuum table has a uniform magnetic majorant on a
fixed punctured configuration. Only the costs at the fixed holes
depend on their scalar labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical

variable {m n : ℕ} {δ : ℝ} {z : Config 2 m} {x : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X)

def basePrice (δ : ℝ) (v : Fin m → Symbol) :=
  A.C ^ m * ∏ i, Mixed.cost A.B A.D A.β (δ/128) (v i)

def unitPrice (δ : ℝ) := A.C * A.D * (δ/128) ^ (-A.β)

def external (v : Fin m → Symbol) (z : Config 2 m) (x : Config 2 n) :=
  A.H _ (Fin.append v (fun _ : Fin n => some 0)) (Fin.append z x)

theorem basePrice_pos (hδ : 0 < δ) (v : Fin m → Symbol) : 0 < basePrice A δ v := by
  refine mul_pos (pow_pos A.positive _) (Finset.prod_pos fun i _ => ?_)
  cases v i with
  | none => exact div_pos A.scalar (by positivity)
  | some _ => exact mul_pos A.spin (Real.rpow_pos_of_pos (by positivity) _)

theorem unitPrice_pos (hδ : 0 < δ) : 0 < unitPrice A δ :=
  mul_pos (mul_pos A.positive A.spin) (Real.rpow_pos_of_pos (by positivity) _)

theorem external_bound (v : Fin m → Symbol) (h : Apart δ z x) :
    |external A v z x| ≤ basePrice A δ v * unitPrice A δ ^ n *
      ∏ i, near x i ^ (-A.β) := by
  refine (A.bound (Fin.append v (fun _ : Fin n => some 0)) h.range h.split).trans_eq ?_
  have hr : 0 < δ / 128 := div_pos h.size.1 (by norm_num)
  have he (i : Fin n) :
      Mixed.cost A.B A.D A.β (δ / 128 * near x i) (some 0) =
        A.D * (δ/128)^(-A.β) * near x i ^ (-A.β) := by
    rw [Mixed.cost, Real.mul_rpow hr.le (near_pos h.free i).le, mul_assoc]
  simp only [basePrice, unitPrice, Fin.prod_univ_add, walls, Fin.append_left, Fin.append_right,
    he, Finset.prod_mul_distrib, Fin.prod_const, mul_pow, pow_add]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
