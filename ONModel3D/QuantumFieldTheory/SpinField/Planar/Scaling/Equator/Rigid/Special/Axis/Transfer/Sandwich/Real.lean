module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Real
import Mathlib.Tactic.Ring

/-! Rewrite the successive real-time gaps as translates of individual insertions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Probe (Clock chain realValue increments increments_zero increments_succ)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ}

private theorem chain_real_translate (h : Clock C Ω) (B : Fin k → E →L[ℂ] E)
    (u : Fin k → ℝ) (t : ℝ) :
    chain C Ω k (fun i => ((increments (fun j => u j-t) i : ℝ) : ℂ)) B =
      C (-(t:ℂ)) ((List.ofFn (fun i => C (u i:ℂ) * B i * C (-(u i:ℂ)))).prod Ω) := by
  induction k generalizing t with
  | zero =>
    simp only [chain,List.ofFn_zero,List.prod_nil,one_apply_eq_self]
    exact (h.fixed (z := -(t:ℂ)) (by simp)).symm
  | succ k ih =>
    have htail :
        Fin.tail (fun i => ((increments (fun j => u j-t) i : ℝ) : ℂ)) =
          fun i => ((increments (fun j => Fin.tail u j-u 0) i : ℝ) : ℂ) := by
      funext i
      change ((increments (fun j => u j-t) i.succ : ℝ) : ℂ) = _
      rw [increments_succ]
      apply congrArg Complex.ofReal
      cases k with
      | zero => exact Fin.elim0 i
      | succ k =>
        cases i using Fin.cases with
        | zero =>
          rw [increments_zero]
          change (u (0 : Fin (k+1)).succ-t)-(u 0-t) = u (0 : Fin (k+1)).succ-u 0
          ring
        | succ i =>
          rw [increments_succ]
          change (u i.succ.succ-t)-(u i.castSucc.succ-t) =
            (u i.succ.succ-u 0)-(u i.castSucc.succ-u 0)
          ring
    have hm : C (-(t:ℂ)) * C (u 0:ℂ) = C ((u 0-t : ℝ) : ℂ) := by
      rw [← h.add (by simp : 0 ≤ (-(t:ℂ)).im) (by simp : 0 ≤ (u 0:ℂ).im)]
      congr 1
      push_cast
      ring
    rw [chain,increments_zero,htail,ih (Fin.tail B) (Fin.tail u) (u 0),List.ofFn_succ,List.prod_cons,
      ← hm]
    rfl

theorem realValue_translates (h : Clock C Ω) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) :
    realValue C Ω B u = ⟪Ω,(List.ofFn (fun i => C (u i:ℂ) * B i * C (-(u i:ℂ)))).prod Ω⟫_ℂ := by
  unfold realValue
  rw [show (fun i => ((increments u i : ℝ) : ℂ)) =
      (fun i => ((increments (fun j => u j-0) i : ℝ) : ℂ)) by simp only [sub_zero],
    chain_real_translate h B u 0,Complex.ofReal_zero,neg_zero,h.zero,one_apply_eq_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
