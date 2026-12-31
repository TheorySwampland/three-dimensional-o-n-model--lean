module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Secant
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Start the forward difference walk at the remainder. Each full
step adds just one translated discrepancy at the observation wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open Filter MeasureTheory Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Displacement (step)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {X Z : Observable} {m r n : ℕ} {s A B : ℝ} {i : Fin 3}

theorem walk (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z)
    (hs : 0 ≤ s) (he : s • Z = shift (m • step i) X - X)
    (hr : prediction (shift (r • step i) X - X) n ≤ A)
    (k : ℕ) (hp : ∀ a ≤ r + m*k, prediction (shift (a • step i) Z - Z) n ≤ B) :
    prediction (shift ((r+m*k) • step i) X - X - ((k:ℝ)*s) • Z) n ≤ A + k*s*B := by
  induction k with
  | zero => simpa using hr
  | succ k ih =>
    have hl : r+m*k ≤ r+m*(k+1) := Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.le_succ k)) r
    let v := (r+m*k) • step i
    have hv : s • shift v Z = shift (v + m • step i) X - shift v X := by
      rw [← shift_smul,he,shift_sub,shift_shift]
    have ht : shift ((r+m*(k+1)) • step i) X - X - (((k+1:ℕ):ℝ)*s) • Z =
        (shift v X - X - ((k:ℝ)*s) • Z) + s • (shift v Z - Z) := by
      rw [smul_sub,hv,Nat.mul_succ,← Nat.add_assoc,add_smul,Nat.cast_add,Nat.cast_one]
      unfold v
      module
    rw [ht]
    refine (prediction_add_le (((hX.translate v).sub hX).sub (hZ.smul _))
      (((hZ.translate v).sub hZ).smul _) n).trans ?_
    rw [prediction_smul,abs_of_nonneg hs]
    refine (add_le_add (ih fun a ha => hp a (ha.trans hl))
      (mul_le_mul_of_nonneg_left (hp _ hl) hs)).trans_eq ?_
    push_cast
    ring

theorem walk_bound (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z)
    (hs : 0 ≤ s) (he : s • Z = shift (m • step i) X - X)
    (hr : prediction (shift (r • step i) X - X) n ≤ A)
    (k : ℕ) (hp : ∀ a ≤ r + m*k, prediction (shift (a • step i) Z - Z) n ≤ B)
    (h : ℝ) :
    prediction (shift ((r+m*k) • step i) X - X - h • Z) n ≤
      A + k*s*B + |k*s-h| * prediction Z n := by
  let v := (r+m*k) • step i
  have ht : shift v X - X - h • Z =
      shift v X - X - ((k:ℝ)*s) • Z + (k*s-h) • Z := by module
  rw [ht]
  refine (prediction_add_le (((hX.translate v).sub hX).sub (hZ.smul _)) (hZ.smul _) n).trans ?_
  rw [prediction_smul]
  exact add_le_add (walk hX hZ hs he hr k hp) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
