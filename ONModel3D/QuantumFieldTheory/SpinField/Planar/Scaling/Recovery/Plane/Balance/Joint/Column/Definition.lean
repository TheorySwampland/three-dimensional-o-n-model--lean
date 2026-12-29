module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word

/-! Finite expansions with the side legs separated from the two time ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def square (M : Matrix I I ℝ) : Prop := (Mᵀ * M).trace ≤ 1
def contract (M : Matrix I I ℝ) : Prop := ‖M‖ ≤ 1
def traceUnit (M : Matrix I I ℝ) : Prop := mass M ≤ 1

def Separate (A : X → Matrix I I ℝ) (P : Matrix I I ℝ → Prop) (b : ℝ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (c : L → ℝ) (u : L → X → ℝ) (M : L → Matrix I I ℝ),
    (∀ l, 0 ≤ c l) ∧ (∑ l, c l) ≤ b ∧ (∀ l, ∑ x, (u l x)^2 ≤ 1) ∧
    (∀ l, P (M l)) ∧ (∀ x, A x = ∑ l, (c l * u l x) • M l)

def panel (A : X → Matrix I I ℝ) : Matrix X (D I) ℝ :=
  Matrix.of fun x p => A x p.1 p.2

theorem separate_panel (A : X → Matrix I I ℝ) {b : ℝ} (h : mass (panel A) ≤ b) :
    Separate A square b := by
  obtain ⟨c,u,v,hc,he,hu,hv,hA⟩ := spectrum (panel A)
  let M (p : D I) : Matrix I I ℝ := Matrix.of fun i j => v p (i,j)
  refine ⟨D I,inferInstance,c,u,M,hc,he.le.trans h,hu,?_,?_⟩
  · intro p
    have hv' := hv p
    rw [Fintype.sum_prod_type,Finset.sum_comm] at hv'
    simpa only [square,M,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,of_apply,
      pow_two] using hv'
  · intro x
    ext i j
    have hx := congrArg (fun B : Matrix X (D I) ℝ => B x (i,j)) hA
    simpa only [panel,M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,of_apply,
      vecMulVec_apply,mul_assoc] using hx

variable {A : X → Matrix I I ℝ} {P Q : Matrix I I ℝ → Prop} {b b' : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem Separate.nonneg (h : Separate A P b) : 0 ≤ b := by
  obtain ⟨_,_,_,_,_,hc,hb,_⟩ := h
  exact (Finset.sum_nonneg fun i _ => hc i).trans hb

omit [DecidableEq I] [Fintype I] in
theorem Separate.weaken (h : Separate A P b) (hp : ∀ M, P M → Q M) (hb : b ≤ b') :
    Separate A Q b' := by
  obtain ⟨L,f,c,u,M,hc,he,hu,hm,ha⟩ := h
  exact ⟨L,f,c,u,M,hc,he.trans hb,hu,fun i => hp _ (hm i),ha⟩

omit [DecidableEq I] [Fintype I] in
theorem Separate.relabel (h : Separate A P b) (e : Y ≃ X) :
    Separate (fun y => A (e y)) P b := by
  obtain ⟨L,f,c,u,M,hc,he,hu,hm,ha⟩ := h
  refine ⟨L,f,c,fun i y => u i (e y),M,hc,he,?_,hm,fun y => ha (e y)⟩
  intro i
  exact (e.sum_comp (fun x => (u i x)^2)).le.trans (hu i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
