module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Bare.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Index

/-! Recombine the two thermal boards, including a single loaded vertical bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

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
  (Kernel.complexTransfer (β : ℝ) (Angular.canonical n) (f 0) (f 1)).submatrix
    (state n E) (state n E)

def border : _root_.Matrix (d.SpinTable n × e.SpinTable n)
    (d.SpinTable n × e.SpinTable n) ℂ :=
  (_root_.Matrix.diagonal (height β d e f E n)).map Complex.ofReal

def step : Spins d n := (vertical β d n).map Complex.ofReal

theorem step_symm : (step β d n)ᵀ = step β d n := by
  have h : (vertical β d n)ᵀ = vertical β d n := by
    rw [vertical,transpose_mul,transpose_transpose]
  exact congrArg (fun A => _root_.Matrix.map A Complex.ofReal) h

theorem border_eq : border β d e f E n =
    diagonal (fun p => (height β d e f E n p : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [border,Matrix.map_apply,diagonal_apply_eq]
  · simp [border,h]

theorem from_vertical :
    border β d e f E n * (step β d n ⊗ₖ step β e n) * border β d e f E n = full β d e f E n := by
  rw [border_eq]
  ext p q
  simp only [diagonal_mul,mul_diagonal,Matrix.kroneckerMap_apply,step,Matrix.map_apply,
    vertical_apply,full,submatrix_apply,Kernel.complexTransfer,Kernel.transfer,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Strip.Joint.state_vertical β n E p q]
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
    (full β d e f E n)ᵀ = full β d e f E n := by
  rw [← from_vertical,transpose_mul,transpose_mul,← kroneckerMap_transpose,
    step_symm,step_symm,border_eq,diagonal_transpose,mul_assoc]

/-- A probe ratio on a vertical bond modifies the inner layer alone. -/
def loaded (d : Double X) (n : ℕ) (read : d.SpinTable n → d.SpinTable n → ℂ) :
    Spins d n :=
  Matrix.of fun u v => step β d n u v * read u v

theorem from_read (read : d.SpinTable n → d.SpinTable n → ℂ)
    (M : Matrix (d.SpinTable n × e.SpinTable n) (d.SpinTable n × e.SpinTable n) ℂ)
    (hM : ∀ u v, full β d e f E n u v * read u.1 v.1 = M u v) :
    border β d e f E n * (loaded β d n read ⊗ₖ step β e n) * border β d e f E n = M := by
  ext u v
  rw [← hM,← from_vertical,border_eq]
  simp only [diagonal_mul,mul_diagonal,Matrix.kroneckerMap_apply,loaded,Matrix.of_apply]
  ring

theorem from_read_reverse (read : d.SpinTable n → d.SpinTable n → ℂ)
    (M : Matrix (d.SpinTable n × e.SpinTable n) (d.SpinTable n × e.SpinTable n) ℂ)
    (hM : ∀ u v, full β d e f E n u v * read u.1 v.1 = M u v) :
    border β d e f E n * ((loaded β d n read)ᵀ ⊗ₖ step β e n) * border β d e f E n = Mᵀ := by
  have h := congrArg Matrix.transpose (from_read β read M hM)
  rw [transpose_mul,transpose_mul,← kroneckerMap_transpose,step_symm,
    border_eq,diagonal_transpose,← mul_assoc] at h
  rw [border_eq]
  exact h

/-- A bare walk through the actual layers has the prescribed real half-panel amplitude. -/
theorem bare_eq {X P : Type} [Fintype X] (D : Double X) (n b k : ℕ)
    (e : P ≃ (Fin b → D.Ports n 1))
    (z : P × Idle (D.Ports n 1) (D.Ports n 0) (D.Ports n 1 × D.Ports n 0) b k) :
    walk (fun r => (diagonal (cap β D n r)).map Complex.ofReal)
      (fun r => (diagonal (slice β D n r)).map Complex.ofReal)
      (fun _ => (vertical β D n).map Complex.ofReal)
      (flatten (D.Ports n 1) (D.Ports n 0) (D.Ports n 1 × D.Ports n 0) b k e z) =
    (half (Strip.Board.Double.layer β D n) (tip β D n) b k e z).map Complex.ofReal := by
  have hl : (fun r => (leg β D n)ᵀ * diagonal (slice β D n r) * leg β D n) = Strip.Board.Double.layer β D n :=
    funext fun r => (layer_eq β D n r).symm
  rw [flatten_half]
  simpa only [vertical,tip,hl] using
    walk_constant (leg β D n) (cap β D n) (fun r => diagonal (slice β D n r))
      (flatten (D.Ports n 1) (D.Ports n 0) (D.Ports n 1 × D.Ports n 0) b k e z)

end Side

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
