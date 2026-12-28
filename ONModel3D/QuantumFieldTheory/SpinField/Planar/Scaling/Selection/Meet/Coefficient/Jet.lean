module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Transpose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import Mathlib.Analysis.Analytic.ConvergenceRadius

/-! The diagonal polynomial of the operator series is the actual
Bayes polynomial on a finite report. The coefficients depend on the
reference law alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset Reading Reference
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (q : Law Ω) (K : Ω → Law Γ)
    (n : ℕ) (L X : Ω → ℝ)

theorem forward_partial (y : Γ) :
    (forward q K).partialSum (n+1) L y =
      WordJet.read n (Taylor.logarithm (q.posterior K y) L) := by
  rw [FormalMultilinearSeries.partialSum,Finset.sum_apply]
  simp only [forward_apply,WordJet.read]

theorem backward_partial (y : Γ) :
    (backward q K).partialSum (n+1) L X y =
      WordJet.read n (Taylor.response (q.posterior K y) L X) := by
  rw [FormalMultilinearSeries.partialSum,_root_.sum_apply,Finset.sum_apply]
  simp only [backward_apply,WordJet.read]

theorem reverse_partial (d : TestDual Γ) :
    (reverse q K).partialSum (n+1) L d X =
      d (fun y => WordJet.read n (Taylor.response (q.posterior K y) L X)) := by
  rw [FormalMultilinearSeries.partialSum,_root_.sum_apply,_root_.sum_apply]
  simp_rw [reverse_apply]
  rw [← map_sum]
  exact congrArg d (funext fun y => by
    rw [Finset.sum_apply]
    simp only [backward_apply,WordJet.read])

section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {b : ℕ} {K : Channel b A} {S V : Finset Site}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Reading.Tests A F} (Q : Sample D q) (h : K.support S ⊆ V)

theorem predict (p : Letters A) (n : ℕ) :
    Correction.predict Q h p n =
      (backward (Taylor.table q Q.positive V) (Taylor.kernel h)).partialSum (n+1)
        (Taylor.direction p q V) := by
  ext X y
  exact (backward_partial _ _ _ _ X y).symm

theorem defect (p : Letters A) (n : ℕ) (d d' : F →L[ℝ] ℝ) :
    Correction.defect Q h p n d d' =
      d.comp (Correction.expand D V) -
        (reverse (Taylor.table q Q.positive V) (Taylor.kernel h)).partialSum (n+1)
          (Taylor.direction p q V) (d'.comp (Correction.expand D S)) := by
  ext X
  rw [Correction.defect,_root_.sub_apply,_root_.sub_apply,reverse_partial]
  rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
