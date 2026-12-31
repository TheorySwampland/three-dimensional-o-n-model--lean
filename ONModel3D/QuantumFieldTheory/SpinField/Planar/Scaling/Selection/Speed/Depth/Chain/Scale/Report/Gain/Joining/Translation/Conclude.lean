module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Entrance
import Mathlib.Tactic.Linarith

/-! The common cutoff expansion yields a stationary positive letter law in the actual sequence of microscopic trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric Critical NonGaussian
open Meet.Restart (Tight)
open Equator.Rigid (normalizedLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Q : FieldLaw 2} {f : RealTest}
    {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {U : Reader A} {P : ℕ → Sensor (Field 2) A} {T : ℕ → Tilt A}
    {δ K s t B : ℝ} {v : A → ℂ → ℂ} {p : ℕ × ℕ → Letters A}

theorem conclude (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hq : Q ∈ clusterLaws ν S f)
    (h : Placement (normalizedLaw Q) U P T) (hu : Tight U)
    (ht : ∀ m, (T m).Disk δ K) (hb : 0 < B)
    (hc : ∀ᶠ m in atTop, ((T m).zone.card:ℝ) + 1 ≤ B^m)
    (hw : Weights T v) (ha : Ledger T s) (hd : s ≤ δ)
    (hr : ∀ m, ∀ z ∈ ball (0:ℂ) s, (T m).partition z ≠ 0)
    (hs : |t| < s/2)
    {Ω : ℕ × ℕ → Type} [∀ i, MeasurableSpace (Ω i)] (e : ∀ i, Seed.Experiment A (Ω i))
    (hp : Approximates T p) (he : Tilted T p (fun i => Experiment.reports (e i)) t)
    (hz : ∀ᶠ m in atTop, Positive (T m) t) :
    ∃ q : Letters A, Represents (series T) q t ∧ Homogeneous q ∧
      Seed.Arrives (atTop.curry atTop) (fun i => (e i).law) q := by
  have hs' : 0 < s := by linarith only [hs,abs_nonneg t]
  have ht' := ha.tube ht hs' hd hr
  exact entrance hν hS hf hq h hu ht hb hc hw ht' (ha.rate ht') hs e hp he hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
