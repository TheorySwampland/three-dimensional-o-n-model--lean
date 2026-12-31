module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Inlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assemble the low coordinates, reference representatives and
distributed reversals on a finite tower. Length zero uses only
the microscopic correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ C : ℝ}

structure System (V : Fin (m+1) → Type*) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] (X : Fin (m+1) → Type*) [∀ i, Fintype (X i)]
    (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ℝ) where
  Q : ∀ i, V i →L[ℝ] (X i → E)
  S : ∀ i, (X i → E) →L[ℝ] V i
  A : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ
  J : (X 0 → E) →L[ℝ] V 0
  r : Z → ∀ i, X i → ℝ
  P : Z → ∀ i, V i ≃L[ℝ] V i
  project : ∀ i y, Q i (S i y) = y
  first : Inlet (Q 0) J
  back : ∀ j : Fin m, Back (Q j.succ) ((A j).comp (S j.castSucc))
    (fun z => r z j.castSucc) (fun z => r z j.succ) (fun z => P z j.succ) C

namespace System

variable (s : System V X E Z C)

def W (z : Z) (i : Fin (m+1)) : (X i → E) ≃L[ℝ] (X i → E) := weight (s.r z i)

def B : ∀ i, (X i → E) →L[ℝ] V i :=
  Fin.cases s.first.B (fun j => ((s.A j).comp (s.S j.castSucc)).comp (s.back j).R)

theorem B_zero : s.B 0 = s.first.B := rfl

theorem B_succ (j : Fin m) :
    s.B j.succ = ((s.A j).comp (s.S j.castSucc)).comp (s.back j).R := by
  rw [B,Fin.cases_succ]

def chain : Boundary.Chain ℝ V (fun i => X i → E) where
  Q := s.Q
  S := s.S
  A := s.A
  B := s.B
  R j := (s.back j).R
  project := s.project
  right := by
    intro i y
    cases i using Fin.cases with
    | zero => exact s.first.right y
    | succ j =>
      rw [B_succ]
      exact (s.back j).right y
  transfer j y := by rw [B_succ]; rfl

theorem error : ‖s.J - s.chain.B 0‖ ≤ ‖s.J‖ * (‖1 - (s.Q 0).comp s.J‖ * 2) :=
  s.first.error

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
