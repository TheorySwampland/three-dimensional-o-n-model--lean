module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Discrete

/-! The laboratory and continuum limits of one positive experiment supply the same homogeneous microscopic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Meet.Restart (Tight)
open Critical NonGaussian
open Equator.Rigid (normalizedLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Q : FieldLaw 2} {f : RealTest}
    {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {U : Reader A} {P : ℕ → Sensor (Field 2) A} {T : ℕ → Tilt A}
    {δ K s t B : ℝ} {v : A → ℂ → ℂ} {p : ℕ × ℕ → Letters A}

theorem entrance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hq : Q ∈ clusterLaws ν S f)
    (h : Placement (normalizedLaw Q) U P T) (hu : Tight U)
    (ht : ∀ m, (T m).Disk δ K) (hb : 0 < B)
    (hc : ∀ᶠ m in atTop, ((T m).zone.card:ℝ) + 1 ≤ B^m)
    (hw : Weights T v) (ha : Tube T s) (hr : CauchyRate T) (hs : |t| < s/2)
    {Ω : ℕ × ℕ → Type} [∀ i, MeasurableSpace (Ω i)] (e : ∀ i, Seed.Experiment A (Ω i))
    (hp : Approximates T p) (he : Tilted T p (fun i => Experiment.reports (e i)) t)
    (hz : ∀ᶠ m in atTop, Positive (T m) t) :
    ∃ q : Letters A, Represents (series T) q t ∧ Homogeneous q ∧
      Seed.Arrives (atTop.curry atTop) (fun i => (e i).law) q :=
  build h hu (normalized_decay hν hS hf hq) ht hb hc hw ha hr hs e (hp.reports he hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
