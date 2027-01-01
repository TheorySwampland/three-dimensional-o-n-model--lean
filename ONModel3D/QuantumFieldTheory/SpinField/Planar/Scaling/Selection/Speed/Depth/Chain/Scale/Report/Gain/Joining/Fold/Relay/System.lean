module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Display
import Mathlib.Tactic.Ring

/-! Read all contractions on a common finite law before applying conditional predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]

def pairing (Q : Model Ω) (O : Ω → Direction) : (Ω → Direction) →ₗ[Direction] Direction where
  toFun X := Q.law (O*X)
  map_add' X Y := by rw [mul_add,Q.law_add]
  map_smul' c X := by
    change Q.law (O*(c • X)) = c * Q.law (O*X)
    rw [mul_comm c,← Q.law_mul]
    congr 1
    funext x
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring

structure System (Ω κ : Type) [Fintype Ω] where
  law : Model Ω
  inside : ℕ → κ → Ω → Direction
  outside : ℕ → κ → Ω → Direction
  inverse : ℕ → κ → κ → Direction

namespace System

variable (S : System Ω κ)

def row (i : ℕ) (b : κ) := pairing S.law (S.outside i b)

def gain (i : ℕ) (a : κ) : (Ω → Direction) →ₗ[Direction] Direction :=
  ∑ b, S.inverse i a b • S.row i b

def correction (i : ℕ) : (Ω → Direction) →ₗ[Direction] (Ω → Direction) :=
  ∑ a, (S.gain i a).smulRight (S.inside i a)

def step (i : ℕ) : (Ω → Direction) →ₗ[Direction] (Ω → Direction) :=
  LinearMap.id - S.correction i

theorem gain_apply (i : ℕ) (a : κ) (X : Ω → Direction) :
    S.gain i a X = ∑ b, S.inverse i a b * S.law.law (S.outside i b * X) := by
  rw [gain,LinearMap.sum_apply]
  rfl

theorem correction_apply (i : ℕ) (X : Ω → Direction) :
    S.correction i X = ∑ a, S.gain i a X • S.inside i a := by
  rw [correction,LinearMap.sum_apply]
  rfl

theorem step_apply (i : ℕ) (X : Ω → Direction) :
    S.step i X = X - ∑ a, S.gain i a X • S.inside i a := by
  rw [← S.correction_apply]
  rfl

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
