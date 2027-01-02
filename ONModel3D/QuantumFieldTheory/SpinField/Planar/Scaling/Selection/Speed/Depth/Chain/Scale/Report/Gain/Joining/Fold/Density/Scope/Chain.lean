module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Room
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use exact nested odd boxes. At each step all retained fine sites are grouped into complete parent cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def reach (m t e i : ℕ) := (fun n => combine n m)^[t-i] e

theorem finish (m t e : ℕ) : reach m t e t = e := by
  rw [reach,Nat.sub_self,Function.iterate_zero_apply]

theorem step {t i : ℕ} (hi : i < t) (m e : ℕ) :
    reach m t e i = combine (reach m t e (i+1)) m := by
  unfold reach
  rw [show t-i = t-(i+1)+1 by omega,Function.iterate_succ_apply']

theorem interval {t i : ℕ} (hi : i ≤ t) (m e : ℕ) :
    e ≤ reach m t e i ∧ reach m t e i ≤ reach m t e 0 := by
  let f := fun n => combine n m
  have hm : Monotone (fun u : ℕ => f^[u] e) :=
    monotone_nat_of_le_succ fun u => by
      rw [Function.iterate_succ_apply']
      exact le_combine _ _
  exact ⟨hm (Nat.zero_le (t-i)),hm (show t-i ≤ t-0 by omega)⟩

theorem growth (m t e : ℕ) :
    1+reach m t e 0 ≤ (width m + m + 1)^t*(1+e) := by
  unfold reach
  rw [Nat.sub_zero]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    let v := (fun n => combine n m)^[t] e
    change 1+(v*width m+m) ≤ (width m+m+1)*(1+v)
    nlinarith

theorem bound (ha : PositiveScale l (scale j)) (b m d : ℕ) :
    Bounded l (scale j)
      (fun s => (reach m (d*j s) (radius (scale j) b s) 0:ℝ)) := by
  let C := width m + m + 1
  have hC := positive l (scale j) (show (0:ℝ) ≤ d*C by positivity)
  obtain ⟨L,hL,h⟩ := hC.mul ((constant ha zero_le_one).add (bounded_radius ha b) ha)
  refine ⟨L,hL,?_⟩
  filter_upwards [h] with s hs
  refine ⟨Nat.cast_nonneg _,le_trans ?_ hs.2⟩
  have ht := (Nat.cast_le (α := ℝ)).mpr
    ((Nat.le_add_left ..).trans (growth m (d*j s) (radius (scale j) b s)))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add 1 _,Nat.cast_one] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [exact_window,show d*(C:ℝ)*(j s) = ((d*j s:ℕ):ℝ)*C by push_cast; ring,
    Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
