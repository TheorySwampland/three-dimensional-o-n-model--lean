module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Realize all the private readings over the same random field.
The quadratic error at a single mesh is exactly the error on this
coupling, without changing the field realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}

abbrev Space (A : Type) := Field 2 × (ℕ → Site → A)

def letters (n : ℕ) (p : Space A) := p.2 n

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_letters (n : ℕ) : Measurable (letters (A := A) n) :=
  (measurable_pi_apply n).comp measurable_snd

structure Coupled (μ : FieldLaw 2) (U : ℕ → Sensor (Field 2) A)
    (ρ : Measure (Space A)) : Prop where
  field : MeasurePreserving Prod.fst ρ μ.toMeasure
  pair : ∀ n, MeasurePreserving (fun p : Space A => (p.1,letters n p)) ρ (joint (U n) μ)

theorem couple (μ : FieldLaw 2) (U : ℕ → Sensor (Field 2) A) :
    ∃ ρ, IsProbabilityMeasure ρ ∧ Coupled μ U ρ := by
  obtain ⟨ρ,hρ,hf,hp⟩ := Recovery.Block.Coupling.assemble μ.toMeasure (fun n => letter (U n))
  exact ⟨ρ,hρ,⟨measurable_fst,hf⟩,fun n => ⟨measurable_fst.prodMk (measurable_letters n),hp n⟩⟩

variable {ρ : Measure (Space A)} {V : Finset Site} {g : (Site → A) → ℝ}

theorem Coupled.word (h : Coupled μ U ρ) {n : ℕ} (hd : (U n).draw μ = q) :
    MeasurePreserving (letters n) ρ q.toMeasure :=
  (visible hd).comp (h.pair n)

theorem pull {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {p : Measure Ω} {ν : Measure Ξ} {F : Ω → Ξ} (hp : MeasurePreserving F p ν)
    {f : Ξ → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (F x) ∂p) = ∫ y, f y ∂ν := by
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf).symm

variable [Nonempty A]

theorem word_two (hg : DependsOn g (V : Set Site)) (p : Letters A) :
    MemLp g 2 p.toMeasure := by
  obtain ⟨C,hC⟩ := word_bounded hg
  exact MemLp.of_bound (word_measurable hg).aestronglyMeasurable C
    (.of_forall fun w => (Real.norm_eq_abs _).trans_le (hC w))

theorem Coupled.square (h : Coupled μ U ρ) (n : ℕ) (hg : DependsOn g (V : Set Site))
    {f : SpinTest 2} (hf : MemLp (fun ω : Field 2 => ω f) 2 μ.toMeasure) :
    (∫ p, (g (letters n p) - p.1 f)^2 ∂ρ) =
      ∫ ω, ∫ y, (g y - ω f)^2 ∂(U n).given ω ∂μ.toMeasure := by
  have hv := visible (U := U n) (μ := μ) rfl
  have h₁ := (word_two hg ((U n).draw μ)).comp_measurePreserving hv
  have h₂ := hf.comp_measurePreserving (hidden (U n) μ)
  have hi : Integrable (fun p : Field 2 × (Site → A) => (g p.2 - p.1 f)^2)
      (joint (U n) μ) := (h₁.sub h₂).integrable_sq
  exact (pull (h.pair n) hi.aestronglyMeasurable).trans (Measure.integral_compProd hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
