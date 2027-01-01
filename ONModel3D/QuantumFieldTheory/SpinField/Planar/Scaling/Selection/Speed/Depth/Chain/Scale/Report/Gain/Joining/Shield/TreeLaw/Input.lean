module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Earlier

/-! Use the inner microscopic limit at the exact fixed height needed
by the projected trial, including its exterior sensors. The input is
the joint law of all words, with no independence after integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw


open Filter
open Physical.Window (region shortRows Available)
open Experiment (Pixels)
open Experiment.Layout (forest)
open Recovery.Layer.Band.Tree (child)
open scoped Topology

variable {T : Translation.Tilt (Word B m)} {τ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (R N : ℕ) (depth : ℕ → ℕ) (H : Word B m → Law B) (K : Rules B m)

local notation "L₀" => charts T R N
local notation "Λ" => areas p R depth T
local notation "rows₀" => privateRows p σ h ht R N depth
local notation "a₀" => samples p σ h ht R N depth


open Critical
open Equator.Rigid (normalizedLaw)
open Experiment.Reading (InnerLimit regroup)

variable {j : ℕ} {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}

theorem initial
    (hp : InnerLimit ν Q a₀ H U₀ ((L₀).grow (j+1)).leaf j)
    (x : ↥((L₀).grow (j+1)).leaf → Word B m) :
    Tendsto (fun i => ∫ ω, ∏ z : ↥((L₀).grow (j+1)).leaf, ∏ d,
      (source (rows₀ H K i) H (depth i) j ω (child m z.val d)).mass (x z d) ∂ν.toMeasure)
      atTop (𝓝 (entries ((regroup U₀ m).draw (normalizedLaw Q)) ((L₀).grow (j+1)).leaf x)) := by
  refine (hp x).congr' (.of_forall fun i => ?_)
  have he : source (rows₀ H K i) H (depth i) j = (a₀ i).rawReader H (j+1) :=
    raw (a₀ i) H K j
  dsimp only
  rw [he]

theorem observed (hd : Tendsto depth atTop atTop)
    (hp : InnerLimit ν Q a₀ H U₀ ((L₀).grow (j+1)).leaf j) :
    Converges ν H atTop ((L₀).grow (j+1)) Λ
      (fun i => shortRows L₀ (Λ i) j (depth i) (rows₀ H K i) H)
      (entries ((regroup U₀ m).draw (normalizedLaw Q)) ((L₀).grow (j+1)).leaf)
      (fun z => mixed H K j z.val) :=
  converges (K := fun _ => K) (.of_forall (install p σ h ht R N depth H K))
    (hd.eventually (eventually_gt_atTop j)) (fun _ _ _ _ => tendsto_const_nhds)
    (initial p σ h ht R N depth H K hp)

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
