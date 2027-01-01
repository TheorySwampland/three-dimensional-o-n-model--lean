module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Loss
import Mathlib.Tactic.Linarith

/-! Keep the identical coupled mesh when comparing a single rare marginal and the full product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory Reference Reflect.Readout
open Frontier (Bounded reading bounded_reading moment)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Division (Space Coupled Moments Restores letters center Covers pull restore Close)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}
    {ν : Measure (Space A)} [IsProbabilityMeasure ν] {n : ℕ} {r s ε η C : ℝ}
    {R : I → Set (Point 2)} {X : I → Field 2 → ℝ}
    {T : I → Finset Site} {f : I → (Site → A) → ℝ}

theorem moved {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {l : Measure Ω} {l' : Measure Ω'} {k : Ω → Ω'} {g : I → Ω' → ℝ}
    (h : MeasurePreserving k l l') (hg : ∀ i, Bounded (g i)) (S : Finset I) :
    moment l (fun i => g i ∘ k) S = moment l' g S :=
  pull h (bounded_reading (I := S) fun i _ => hg i).measurable.aestronglyMeasurable

theorem report {T : Finset Site} {g : (Site → A) → ℝ} (h : Reads T g) : Bounded g :=
  ⟨(Division.unit_word h).1,h.pos,h.unit⟩

theorem rare {T : Finset Site} {g : (Site → A) → ℝ} {Z : Field 2 → ℝ}
    (hν : Coupled μ U ν) (hd : (U n).draw μ = q)
    (hg : Reads T g) (hZ : Bounded Z) (hc : Close ν n Z g ε) :
    (∫ y, g y ∂q.toMeasure) ≤ (∫ ω, Z ω ∂μ.toMeasure) + ε := by
  have hq := report hg
  have hx : Integrable (fun p : Space A => Z p.1) ν :=
    (show Bounded (fun p : Space A => Z p.1) from
      ⟨hZ.measurable.comp measurable_fst,fun x => hZ.lower _,fun x => hZ.upper _⟩).integrable _
  have hy : Integrable (fun p : Space A => g (Division.letters n p)) ν :=
    (show Bounded (fun p : Space A => g (Division.letters n p)) from
      ⟨hq.measurable.comp (Division.measurable_letters _),
        fun x => hq.lower _,fun x => hq.upper _⟩).integrable _
  rw [← pull (hν.word hd) hq.measurable.aestronglyMeasurable,
    ← pull hν.field hZ.measurable.aestronglyMeasurable]
  have hb : |∫ p, Z p.1 - g (Division.letters n p) ∂ν| ≤ ε :=
    abs_integral_le_integral_abs.trans hc
  have he := abs_le.mp hb
  rw [integral_sub hx hy] at he
  linarith only [he.1]

theorem joint (hν : Coupled μ U ν) (hd : (U n).draw μ = q)
    (hf : ∀ i, Reads (T i) (f i)) (hx : ∀ i, Bounded (X i))
    (he : ∀ i, Close ν n (X i) (f i) ε) (S : Finset I) :
    moment μ.toMeasure X S ≤ moment q.toMeasure f S + (S.card:ℝ)*ε := by
  have hh i : Bounded (X i ∘ Prod.fst : Space A → ℝ) :=
    ⟨(hx i).measurable.comp measurable_fst,fun x => (hx i).lower _,fun x => (hx i).upper _⟩
  have hu i : Bounded (f i ∘ Division.letters n) :=
    ⟨(report (hf i)).measurable.comp (Division.measurable_letters _),
      fun x => (hf i).pos _,fun x => (hf i).unit _⟩
  rw [← moved hν.field hx,← moved (hν.word hd) (fun i => report (hf i))]
  exact moment_sub hh hu he S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
