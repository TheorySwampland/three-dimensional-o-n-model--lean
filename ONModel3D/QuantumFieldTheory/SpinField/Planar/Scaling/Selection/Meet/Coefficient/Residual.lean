module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Jet
import Mathlib.Tactic.Positivity

/-! The joint error uses the reference second moment on the new
window and the norm of a signed law on the old window. The very
same perturbation and cutoff occur on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset Reading Reference
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (q : Law Ω) (K : Ω → Law Γ)
    (n : ℕ) (L : Ω → ℝ) (L' : Γ → ℝ) (d : TestDual Ω) (d' : TestDual Γ)

def logError : ℝ :=
  Real.sqrt ((q.bind K).mean fun y => (L' y - (forward q K).partialSum (n+1) L y)^2)

def lawError : ℝ :=
  ‖d - (reverse q K).partialSum (n+1) L d'‖

section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q p' q' : Letters A} {b : ℕ} {K : Channel b A} {S V : Finset Site}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Reading.Tests A E} {D : Reading.Tests A F}
    (P : Sample B p) (Q : Sample D q) (h : K.support S ⊆ V)

theorem logError_bound (hp : K.push p = p') (hq : K.push q = q') (n : ℕ) :
    logError (Taylor.table q Q.positive V) (Taylor.kernel h) (n+1)
      (Taylor.direction p q V) (Taylor.direction p' q' S) ≤
        Real.sqrt (Taylor.remainder P Q h n 2 0) := by
  rw [logError,← hp,← hq,Taylor.push_mean,Taylor.remainder]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  rw [forward_partial,sq_abs]
  exact le_add_of_nonneg_right (by positivity)

theorem lawError_eq (p : Letters A) (n : ℕ) (d d' : F →L[ℝ] ℝ) :
    lawError (Taylor.table q Q.positive V) (Taylor.kernel h) n (Taylor.direction p q V)
      (d.comp (Correction.expand D V)) (d'.comp (Correction.expand D S)) =
        ‖Correction.defect Q h p n d d'‖ := by
  rw [defect,lawError]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
