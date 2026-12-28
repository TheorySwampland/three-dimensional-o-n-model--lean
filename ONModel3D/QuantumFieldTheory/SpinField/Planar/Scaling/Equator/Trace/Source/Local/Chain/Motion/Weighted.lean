module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Table

/-! Rigid derivatives on a cropped report table, tested against
any number of external marks from the full experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Mesh.Root (Trim)
open Mesh.Chain (observedTable Ordered)

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {ν : Grid.Law} {c E F : ℝ} {u : J ↪ I} {n : ℕ} {e : Fin n ↪ I × Fin 2}

def motionPrice (a B c : ℝ) (n L : ℕ) :=
  Real.exp (-((L : ℝ) ^ 2) / 4) * Real.sqrt (Real.sqrt (markCost a B c n))

def Weighted (ν : Grid.Law) (T : Grid.Table I) (U : Grid.Table J) (u : J ↪ I)
    (e : Fin n ↪ I × Fin 2) (c E : ℝ) : Prop :=
  ∃ V : ∀ p, Ordered (observedTable U ν (Trim.restrict u p)),
    (∀ j a b, MeanAbs (joint ν I).toMeasure
      (fun p => (V p).totalPair j a b * mark T e c p) E) ∧
    (∀ j k, j ≠ k → ∀ a b d, MeanAbs (joint ν I).toMeasure
      (fun p => (V p).totalTriple j k a b d * mark T e c p) E)

theorem Weighted.mono (hw : Weighted ν T U u e c E) (h : E ≤ F) :
    Weighted ν T U u e c F := by
  obtain ⟨V, h₂, h₃⟩ := hw
  exact ⟨V, fun j a b => (h₂ j a b).mono h, fun j k hj a b d =>
    (h₃ j k hj a b d).mono h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
