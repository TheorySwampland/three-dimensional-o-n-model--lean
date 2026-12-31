module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Stopped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Uniform

/-! Supply all support and measurability conditions of the actual
multibox comparison. The same subtrees serve the two batches and
the unweighted hit tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open MeasureTheory NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Frontier.Letter (Copies)
open Frontier.Letter.Physical (Screening as_record)
open Experiment (Rows PricesAt)
open Shield.Lattice (Mesh)
open Spot (panel station probes reweight)
open LayerBridge.Exterior (read)
open Real (exp)

variable [Fintype B] [Fintype U] [Nonempty B] [Nonempty U]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {r₀ k K : ℕ} {c R : ℝ} {D : Frontier.Layout T}
    {q : T → Spot L s.length} {M : Mesh T R K} {p : ScaleMap M c r₀}
    {r : Rows L B} {τ : Balance.Track B ρ J b G}
    {a : PricesAt B m Z} {hν : IsFreeBoundaryState betaChi ν}
    {d : ℕ} {θ χ ε A : ℝ} {w : T → Weight L.region (L.State B U)}

namespace Room

variable (g : Room q M p D)

theorem fits (τ : Balance.Track B ρ J b G) (h : ∀ i, (q i).Fits σ) (hr : Sensor.Reads σ r) :
    g.region.Fits (read L.region) (r.book τ) :=
  Layer.fits (u := g.region) (Sensor.feeds r τ hr) (S := fun i => (q i).raw)
    (H := fun i => (q i).known σ b s) (fun i => (q i).subtree σ b (h i))
    (fun i _ hj => p.inner (g.raw i _ (subset_neighborhood _ hj)))

def report (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (w : T → Weight L.region (L.State B U)) (i : T) :=
  (probes σ b s q w i).fixed.represent.choose

def screening (h : ∀ i, (q i).Fits σ) (hr : Sensor.Reads σ r)
    (h₀ : ∀ i, D.level i ≤ D.last → ∃ n, (q i).Above n)
    (hj : ∀ i, D.pivot ≤ D.level i →
      (∫ x, (probes σ b s q w i).hit θ x ∂(r.restart τ a k hν).base.law) ≤ ε)
    (hu : @Copies T L.Index (L.State B U) (L.letter B U) D r₀ L.region _ _ _ _ _ _ _
      g.region ν (r.restart τ a k hν).base (r.restart τ a k hν).base_prob (a.tilt L b k)
      (report q σ b w) A χ ε (fun i => D.level i + d < D.pivot))
    (hl : @Copies T L.Index (L.State B U) (L.letter B U) D r₀ L.region _ _ _ _ _ _ _
      g.region ν (r.restart τ a k hν).base (r.restart τ a k hν).base_prob (a.tilt L b k)
      (report q σ b w) A χ ε (fun i => D.pivot ≤ D.level i + d)) :
    Screening (r.restart τ a k hν) D (probes σ b s q w) (report q σ b w) r₀ d θ A χ ε where
  zone := g.region
  fits := g.fits τ h hr
  wall i _ := seen (u := g.region) ((q i).wall σ b (w i) (h i))
    (fun _ hj => p.inner (g.raw i _ hj))
  local_hit := hj
  fixed i hi := as_record ((h₀ i hi).choose_spec.no_pins (σ := σ) (b := b) (w := w i))
  inside i _ := seen (u := g.region) ((q i).fixed σ b (w i) (h i))
    (fun _ hj => p.inner (g.raw i _ (subset_neighborhood _ hj)))
  upper := hu
  lower := hl

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
