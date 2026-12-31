module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Clip

/-! A weighted microscopic redraw on a fixed pair of boxes. The score
uses a common exterior term. Matching only restricts the likelihood
identity, while calibration uses identical pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical


variable {A Ω : Type} [Nonempty A] [MeasurableSpace Ω] {r R n : ℕ} {M : ℝ}

def agrees (r : ℕ) (x z : Word A R) : Prop :=
  ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j

structure Redraw (A Ω : Type) [Nonempty A] [MeasurableSpace Ω] (r n R : ℕ) (M : ℝ) where
  post : Word A R → ProbabilityMeasure Ω
  draw : Word A R → Word A R → ProbabilityMeasure Ω
  localValue : Site → Word A R → Ω → ℝ
  defect : Site → Word A R → Ω → ℝ
  offset : Word A R → Ω → ℝ
  tested : ∀ i ∈ box n, ∀ x, Test (localValue i x) M
  measured : ∀ i ∈ box n, ∀ x, Measurable (defect i x)
  outside : ∀ z, Measurable (offset z)
  retain : ∀ x z, agrees r x z → ∀ g : ℝ → ℝ, ∀ B, Test (g ∘ offset z) B →
    (∫ ω, g (offset z ω) ∂(draw x z).toMeasure) = ∫ ω, g (offset z ω) ∂(post z).toMeasure

namespace Redraw

variable (w : Redraw A Ω r n R M)

def sum (x : Word A R) (ω : Ω) := ∑ i ∈ box n, w.localValue i x ω

def size (n : ℕ) (M : ℝ) := ((box n).card:ℝ)*M

def exponent (x z : Word A R) (ω : Ω) :=
  w.sum x ω + (∑ i ∈ box n, w.defect i x ω) - w.offset z ω

def Exact (q : Word A R → ℝ) : Prop :=
  ∀ x z, agrees r x z → (∫ ω, exp (w.exponent x z ω) ∂(w.draw x z).toMeasure) = q x / q z

def surrogate (x z : Word A R) (ω : Ω) := w.sum x ω - clip (size n M) (w.offset z ω)

def clipping (z : Word A R) (ω : Ω) := Reflect.Trial.loss (w.offset z ω - clip (size n M) (w.offset z ω))

def calibration (z : Word A R) := ∫ ω, Reflect.Trial.loss (w.exponent z z ω) ∂(w.post z).toMeasure

def fault (ρ : ProbabilityMeasure Ω) (x : Word A R) :=
  ∑ i ∈ box n, ∫ ω, Reflect.Trial.loss (w.defect i x ω) ∂ρ.toMeasure

def fee (P : Site → Word A R → ℝ) (i : Site) (ρ : ProbabilityMeasure Ω) (x : Word A R) :=
  |(∫ ω, w.localValue i x ω ∂ρ.toMeasure) - P i x| +
    ∫ ω, Reflect.Trial.loss (w.defect i x ω) ∂ρ.toMeasure

def total (P : Site → Word A R → ℝ) (ρ : ProbabilityMeasure Ω) (x : Word A R) :=
  ∑ i ∈ box n, w.fee P i ρ x

end Redraw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
