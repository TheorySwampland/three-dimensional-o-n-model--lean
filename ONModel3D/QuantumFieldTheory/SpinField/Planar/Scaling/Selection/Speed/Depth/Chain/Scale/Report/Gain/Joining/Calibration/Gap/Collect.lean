module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Adjustment

/-! Sum the individual sweeps with their original Fourier coefficients.
Every term that can see the distinguished child has a nonempty support,
so both resulting rows sum to zero before taking an exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bundle

open Finset
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Active Mode Fourier)
open scoped Classical

variable {A E Θ : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {t Δ C : ℝ} (b : Bundle A E m r t) (P : Fourier m A Θ Δ C)

def edit (i : Grid m) (w : Word A m) (a : A) : (A → E) →L[ℝ] ℝ :=
  ∑ θ, ∑ s : Active m t, ∑ j, P.coefficient a θ s.val j • (b.sweep s j i).edit w

def release (i : Grid m) (a : A) : (A → E) →L[ℝ] E :=
  ∑ θ, ∑ s : Active m t, ∑ j, P.coefficient a θ s.val j • (b.sweep s j i).output

theorem centered {G : Type} [AddCommGroup G] [Module ℝ G]
    (f : ∀ s : Active m t, (Fin s.val.card → Mode A) → G)
    (h : ∀ s j, s.val = ∅ → f s j = 0) :
    ∑ a, ∑ θ, ∑ s : Active m t, ∑ j, P.coefficient a θ s.val j • f s j = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun θ _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_smul,P.coefficient_total]
  by_cases hs : s.val = ∅
  · rw [h s j hs,smul_zero]
  rw [ite_eq_right hs,zero_smul]

theorem edit_zero (i : Grid m) (w : Word A m) : ∑ a, b.edit P i w a = 0 :=
  centered P (t := t) (fun s j => (b.sweep s j i).edit w)
    fun s j hs => b.silent_edit s j (by rw [hs]; exact notMem_empty _) w

theorem release_zero (i : Grid m) : ∑ a, b.release P i a = 0 :=
  centered P (t := t) (fun s j => (b.sweep s j i).output)
    fun s j hs => b.silent_output s j (by rw [hs]; exact notMem_empty _)

def adjustment : Adjustment A E m r where
  read := b.edit P
  inner i v w w' hw a := by
    have he : b.edit P i w a = b.edit P i w' a := by
      unfold edit
      exact sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ =>
        congrArg (_ • ·) ((b.sweep s j i).inner w w' hw)
    exact congrArg (fun T : (A → E) →L[ℝ] ℝ => T v) he
  zero i w v _ := by rw [← _root_.sum_apply,b.edit_zero,_root_.zero_apply]

def output (d : Children A E m) (a : A) := ∑ i, b.release P i a (d i)

theorem output_zero (d : Children A E m) : ∑ a, b.output P d a = 0 := by
  unfold output
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← _root_.sum_apply,b.release_zero,_root_.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bundle
end
