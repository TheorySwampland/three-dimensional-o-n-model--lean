module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Alarm
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! One-sided tests of variation of an endpoint.
The two conditional samples pay the same exceptional event under
their own laws. The reference sample needs no boundary reweighting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}

open ProbabilityTheory
open scoped ProbabilityTheory

variable {A : Type} {a : Ω → A} {P : Finset (Finset T)} {δ : ℝ}

def Reads (a : Ω → A) (f : Ω → ℝ) : Prop := ∀ x y, a x = a y → f x = f y

def Compare (μ ν : Measure Ω) (a : Ω → A) (E : ℝ) : Prop :=
  ∀ f : Ω → ℝ, Bounded f → Reads a f →
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) + E

def Cross (μ ν : Measure Ω) (a : Ω → A) (δ : ℝ)
    (P : Finset (Finset T)) (J : T → Ω → ℝ) : Prop :=
  Compare μ ν a (δ + (∫ x, alarm P J x ∂μ) + ∫ x, alarm P J x ∂ν)

theorem Bounded.average (hf : Bounded f) (K : Kernel Ω Ω) [IsMarkovKernel K] :
    Bounded (fun x => ∫ y, f y ∂K x) := by
  refine ⟨(hf.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable,
    fun _ => integral_nonneg hf.lower,fun x => ?_⟩
  exact (integral_mono (hf.integrable (K x)) (integrable_const 1) hf.upper).trans_eq (by simp)

theorem Bounded.iterate (hf : Bounded f) (K C : Kernel Ω Ω)
    [IsMarkovKernel K] [IsMarkovKernel C] (x : Ω) :
    (∫ y, ∫ z, f z ∂C y ∂K x) = ∫ z, f z ∂(C ∘ₖ K) x :=
  (Kernel.integral_comp (hf.integrable ((C ∘ₖ K) x))).symm

theorem Bounded.invariant [IsProbabilityMeasure μ] (hf : Bounded f)
    (K : Kernel Ω Ω) [IsMarkovKernel K] (h : K ∘ₘ μ = μ) :
    (∫ x, ∫ y, f y ∂K x ∂μ) = ∫ y, f y ∂μ := by
  have ht := Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ) (η := K)
    (hf.integrable _)
  simpa only [Kernel.comp_const,Kernel.const_apply,h] using ht.symm

theorem Cross.test (h : Cross μ ν a δ P J) (hf : Bounded f) (ha : Reads a f) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤
      δ + (∫ x, alarm P J x ∂μ) + ∫ x, alarm P J x ∂ν :=
  sub_le_iff_le_add'.mpr (h f hf ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
