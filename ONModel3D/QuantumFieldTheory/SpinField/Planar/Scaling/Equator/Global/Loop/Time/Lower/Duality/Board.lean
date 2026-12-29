module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Positive
import Mathlib.Tactic.Ring

/-! Vertical bonds of the recombined angular transfer and one marked matrix element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Light.Slab
open NonGaussian (betaChi)
open Recovery.Plane.Balance.Heat.Board
open Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports state_vertical)
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

variable {X Y Z P : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z) (E : d.Site ⊕ e.Site ≃ Z) (n : ℕ)

namespace Side

abbrev Spins (d : Double X) (n : ℕ) :=
  _root_.Matrix (d.SpinTable n) (d.SpinTable n) ℂ

abbrev Still (d : Double X) (n b k : ℕ) :=
  Rest (d.Ports n 1) (d.Ports n 0) b k

def full : _root_.Matrix (d.SpinTable n × e.SpinTable n)
    (d.SpinTable n × e.SpinTable n) ℂ :=
  (Kernel.complexTransfer betaChi (Angular.canonical n) (f 0) (f 1)).submatrix
    (state n E) (state n E)

def border : _root_.Matrix (d.SpinTable n × e.SpinTable n)
    (d.SpinTable n × e.SpinTable n) ℂ :=
  (_root_.Matrix.diagonal (height d e f E n)).map Complex.ofReal

def step : Spins d n := (vertical d n).map Complex.ofReal

theorem step_symm : (step d n)ᵀ = step d n := by
  have h : (vertical d n)ᵀ = vertical d n := by
    rw [vertical,transpose_mul,transpose_transpose]
  exact congrArg (fun A => _root_.Matrix.map A Complex.ofReal) h

theorem border_eq : border d e f E n =
    diagonal (fun p => (height d e f E n p : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [border,Matrix.map_apply,diagonal_apply_eq]
  · simp [border,h]

theorem from_vertical :
    border d e f E n * (step d n ⊗ₖ step e n) * border d e f E n = full d e f E n := by
  rw [border_eq]
  ext p q
  simp only [diagonal_mul,mul_diagonal,Matrix.kroneckerMap_apply,step,Matrix.map_apply,
    vertical_apply,full,submatrix_apply,Kernel.complexTransfer,Kernel.transfer,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [state_vertical n E p q]
  unfold height
  let r := (Fintype.card (Z → Angular.Bits n) : ℝ)
  have he : r⁻¹ = (Real.sqrt r)⁻¹ ^ 2 := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  dsimp only [r] at he
  let F : Fintype (Z → Angular.Bits n) := inferInstance
  let F' := @Pi.instFintype Z (fun _ => Angular.Bits n)
    (fun a b => Classical.propDecidable (a = b)) ‹Fintype Z› (fun _ => inferInstance)
  rw [← @Fintype.card_congr _ _ F F' (Equiv.refl _), he]
  ring

variable {d e f E n}

theorem full_symm (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z)
    (E : d.Site ⊕ e.Site ≃ Z) (n : ℕ) :
    (full d e f E n)ᵀ = full d e f E n := by
  rw [← from_vertical,transpose_mul,transpose_mul,← kroneckerMap_transpose,
    step_symm,step_symm,border_eq,diagonal_transpose,mul_assoc]

/-- A probe ratio on a vertical bond modifies the inner layer alone. -/
def loaded (d : Double X) (n : ℕ) (read : d.SpinTable n → d.SpinTable n → ℂ) :
    Spins d n :=
  Matrix.of fun u v => step d n u v * read u v

theorem from_read (read : d.SpinTable n → d.SpinTable n → ℂ)
    (M : Matrix (d.SpinTable n × e.SpinTable n) (d.SpinTable n × e.SpinTable n) ℂ)
    (hM : ∀ u v, full d e f E n u v * read u.1 v.1 = M u v) :
    border d e f E n * (loaded d n read ⊗ₖ step e n) * border d e f E n = M := by
  ext u v
  rw [← hM,← from_vertical,border_eq]
  simp only [diagonal_mul,mul_diagonal,Matrix.kroneckerMap_apply,loaded,Matrix.of_apply]
  ring

theorem from_read_reverse (read : d.SpinTable n → d.SpinTable n → ℂ)
    (M : Matrix (d.SpinTable n × e.SpinTable n) (d.SpinTable n × e.SpinTable n) ℂ)
    (hM : ∀ u v, full d e f E n u v * read u.1 v.1 = M u v) :
    border d e f E n * ((loaded d n read)ᵀ ⊗ₖ step e n) * border d e f E n = Mᵀ := by
  have h := congrArg Matrix.transpose (from_read read M hM)
  rw [transpose_mul,transpose_mul,← kroneckerMap_transpose,step_symm,
    border_eq,diagonal_transpose,← mul_assoc] at h
  rw [border_eq]
  exact h

end Side

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
