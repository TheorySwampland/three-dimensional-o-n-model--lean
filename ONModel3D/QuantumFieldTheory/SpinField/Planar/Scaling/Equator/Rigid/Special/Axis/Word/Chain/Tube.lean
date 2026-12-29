module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Damp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The imaginary time differences of the full spacetime tube are
exactly the positive gaps needed by the magnetic clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Complex QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Projection.Entire.Energy.Insertion
open scoped InnerProductSpace

variable {n : ℕ} {α : Type*} [Sub α]

def increments (v : Fin n → α) (i : Fin n) : α :=
  if i.val = 0 then v i else v i - v ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

theorem increments_zero (v : Fin (n+1) → α) : increments v 0 = v 0 := rfl

theorem increments_succ (v : Fin (n+1) → α) (j : Fin n) :
    increments v j.succ = v j.succ - v j.castSucc := by
  simp [increments]
  rfl

def gaps (Z : ComplexConfig 2 n) : Fin n → ℂ := increments fun i => Z i 0

theorem gaps_diff (n : ℕ) : Differentiable ℂ (gaps (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i.val = 0 <;> simp only [gaps,increments,hi,ite_true,ite_false] <;> fun_prop

theorem gaps_pos {Z : ComplexConfig 2 n} (hz : Z ∈ forwardTube 2 n) (i : Fin n) :
    0 < (gaps Z i).im := by
  have he := (hz i).1
  by_cases hi : i.val = 0
  · simpa only [gaps,increments,hi,ite_true,Pi.sub_apply,Pi.zero_apply,sub_zero] using he
  simpa only [gaps,increments,hi,ite_false,Pi.sub_apply,sub_im] using he

theorem gaps_path {X : Config 2 n} {ε : ℝ} {z : ℂ} (he : 0 < ε)
    (hz : z ∈ Ordered.domain X ε) (i : Fin n) :
    ε/2 < (gaps (Ordered.path X ε z) i).im := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      rw [gaps,increments_zero]
      simp [Ordered.path]
      linarith only [he,(abs_lt.mp (hz 0)).1]
    | succ j =>
      rw [gaps,increments_succ,sub_im]
      simpa [Ordered.path,Ordered.slice] using
        Ordered.separated he hz j.castSucc j.succ Fin.castSucc_lt_succ

theorem gaps_approach (X : Config 2 n) (ε : ℝ) (i : Fin n) :
    gaps (approach X (steps n) ε) i =
      (increments (fun j => X j 0) i : ℂ) + (ε:ℂ)*I := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero => simp [gaps,increments_zero,approach,steps,UniqueCFT.Diamond.time]
    | succ j =>
      simp [gaps,increments_succ,approach,steps,UniqueCFT.Diamond.time]
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

def amplitude (C : ℂ → E →L[ℂ] E) (Ω : E) (B : Fin n → E →L[ℂ] E)
    (Z : ComplexConfig 2 n) : ℂ := ⟪Ω,chain C Ω n (gaps Z) B⟫_ℂ

theorem Clock.amplitude_diff (h : Clock C Ω) (B : Fin n → E →L[ℂ] E) :
    DifferentiableOn ℂ (amplitude C Ω B) (forwardTube 2 n) :=
  (innerSL ℂ Ω).differentiable.comp_differentiableOn
    ((h.chain_differentiable n B).comp (gaps_diff n).differentiableOn
      (fun _ hz => gaps_pos hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
