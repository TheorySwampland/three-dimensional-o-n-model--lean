module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Chain
import Mathlib.Tactic.Linarith

/-! Choose a single outer ratio large enough for the signed equation and each of the ordinary reverse readings. -/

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

def ratio (P m : ℕ) := 16 + (P+2)*(width m+m+2)

theorem ratio_floor (P m : ℕ) : 16 ≤ ratio P m :=
  Nat.le_add_right ..

structure Space (P m M r N : ℕ) : Prop where
  twice : M+M ≤ N
  large : combine M m + r ≤ N
  paid : P*(1+(combine M m + r)) ≤ N
  top : r ≤ combine N m / 16
  outer : combine M m ≤ 3*combine N m / 4

theorem space {M r N : ℕ} (hM : 1 ≤ M) (hr : r ≤ M) (hN : ratio P m*M ≤ N) :
    Space P m M r N := by
  have he : 1+(combine M m+r) ≤ (width m+m+2)*M := by
    rw [combine]
    nlinarith only [hr,hM,Nat.mul_le_mul_left m hM]
  have ha : (P+2)*(1+(combine M m+r)) ≤ N := (Nat.mul_le_mul_left (P+2) he).trans (by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right M (Nat.le_add_left _ 16)).trans hN)
  rw [Nat.add_mul] at ha
  have ht := (Nat.mul_le_mul_right M (ratio_floor P m)).trans hN
  have hc := le_combine N m
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
