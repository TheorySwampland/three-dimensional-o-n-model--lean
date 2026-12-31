module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Field

/-! Build the fine chart and the projected angular law from the
weighted experiment without an independent choice of posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Real (exp)
open Angle (Exterior)

open Shield.Frontier (cell Display)
open Angle.Chart (conditional)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat tilt)

variable [Nonempty A] {X : Type} [MeasurableSpace X]

open Angle (Chart AccurateAt TruncatesAt)
open Reflect.Trial (rungAt)

namespace Field

variable {e : Experiment (Word A m) X} (b : Field e v R u L) {ℓ : ℕ} {E : ℝ}

def joint := e.μ.map (jointRead e b.spin v R)

structure Room (m R u n t ℓ : ℕ) : Prop where
  start : 1 ≤ t
  short : 2*t ≤ ℓ
  large : 8 ≤ ℓ
  space : combine u m + (ℓ+1+7) ≤ combine n m
  full : combine n m + 3*ℓ ≤ combine R m

def chart (h : Room m R u n t ℓ) : Chart A L m R u n t ℓ where
  ν := b.ν
  p := b.p
  P := b.P
  κ := b.κ
  δ := b.δ
  free := b.free
  reported := b.reported
  μ := b.joint
  exterior := b.law.exterior b.outer
  W := b.W
  start := h.start
  short := by have := h.short; omega
  large := h.large
  room := h.space
  full := h.full

theorem fits (h : Room m R u n t ℓ) : (b.chart h).Fits (e.law v R) :=
  b.law.weighted b.outer

theorem table (h : Room m R u n t ℓ) (hE : 0 ≤ E)
    (ha : AccurateAt b.P b.joint.toMeasure (combine u m) t (combine n m) E)
    (ht : TruncatesAt b.P b.joint.toMeasure t (combine n m) E) :
    (b.chart h).Joint (e.law v R) E := by
  refine ⟨hE,fun x => (b.positive x).le,?_,ha,ht,h.short⟩
  intro F B hF
  have he := average e b.measurable b.positive hF
  simp_rw [b.posterior] at he
  exact he

def Realizes (n ℓ : ℕ) : Prop :=
  ∀ i ∈ box n, ∀ᵐ ω ∂e.μ.toMeasure,
    b.W i (Carrier.extend (Seed.read e.report v R ω) i) +
      (∑ a : ↥(box m), rungAt b.ν b.P ℓ (Recovery.Layer.Band.Tree.child m i a)
        (flat (Seed.read e.report v R ω)) (b.spin ω)) =
      e.energy (v+i) (3*ℓ) ω

def realization (h : Room m R u n t ℓ) (hr : b.Realizes n ℓ) : (b.chart h).Realization e v :=
  ⟨b.spin,b.measurable,b.posterior,hr⟩

end Field
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt
end
