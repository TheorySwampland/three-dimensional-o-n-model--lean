module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Seed

/-! Use the measured family itself for every seed estimate, allowing analytic comparisons only on the shrinking central fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Finset MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Carrier.Balance (Book)
open StatisticalMechanics NonGaussian
open Critical NonGaussian Reflect.Readout
open Equator.Rigid (normalizedLaw)
open Meet.Restart (Tight)
open Translation (Tilt Placement Approximates Positive Weights)
open Translation.Interior (Guide Consistent)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m : ℕ} {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {t : Balance.Track A r J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {Q : FieldLaw 2} {F : RealTest}
    {Y : Reader (Word A m)} {P : ℕ → Sensor (Field 2) (Word A m)}
    {T : ℕ → Tilt (Word A m)} {δ₀ D w B u : ℝ} {g : Word A m → ℂ → ℂ}
    {e : Family (ℕ × ℕ) A ν m} {c : Seed.Controls}

theorem interior_seeded (hS : IsRawField S) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν S F)
    (h : Placement (normalizedLaw Q) Y P T) (hu : Tight Y)
    (ht : ∀ n, (T n).Disk δ₀ D) (hb : 0 < B)
    (hc : ∀ᶠ n in atTop, ((T n).zone.card:ℝ) + 1 ≤ B^n)
    (hw : Weights T g) {Φ : ℕ → Translation.Test (Word A m) → ℂ → ℂ}
    (ha : Guide Φ w) (hr : Consistent Φ T u) (hs : |u| < w/2)
    (hp : Approximates T (fun j => (e.volume t j).unweighted))
    (he : Priced e T u) (hz : ∀ᶠ n in atTop, Positive (T n) u)
    {a : ∀ j, (e.volume t j).Readings}
    (hc' : Seed.Source (atTop.curry atTop) (fun j => (e.volume t j).seed (a j)) c) :
    Seeded e (atTop.curry atTop) t c := by
  let z := fun j => (e.volume t j).seed (a j)
  have ht' : Translation.Tilted T (fun j => (e.volume t j).unweighted)
      (fun i => Translation.Experiment.reports (z i)) u := by
    refine Translation.tilted_of_joint z (fun j => (e.volume t j).priorLaw) (fun _ => rfl) ?_
    filter_upwards [he] with n hn
    filter_upwards [hn] with j hj
    exact (e.volume t (n,j)).paid_eq (fun _ x => hj _) _
  obtain ⟨p,_,hh,hp'⟩ := hr.arrival ha hs h hu
    (Translation.normalized_decay e.free hS hf hq) ht hb hc hw z (hp.reports ht' hz)
  exact ⟨a,hc',p,hh,hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
