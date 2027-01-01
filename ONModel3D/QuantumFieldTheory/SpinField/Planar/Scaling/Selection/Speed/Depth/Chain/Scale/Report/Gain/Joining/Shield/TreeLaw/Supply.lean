module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Input

/-! Use the actual restart pixels, with the spatially varying rule
held fixed on this inner sequence. The eventual index is common
to every batch on the chart, even if its angular support grows. -/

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

local notation "r₁" => rows₀ ρ.kernel K
local notation "price₀" => chartPrice h ht R N

open Critical
open Equator.Rigid (normalizedLaw)
open Experiment.Reading (InnerLimit regroup)
open Layer (Spot Room ScaleMap)
open Physical.Window (Certificate)

variable {j a V d : ℕ} {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {R₁ c ε : ℝ} {r₀ : ℕ} {s : List (History.Stage (Word B m × U))}

theorem supply (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (hd : Tendsto depth atTop atTop)
    (hp : InnerLimit ν Q a₀ ρ.kernel U₀ ((L₀).grow (j+1)).leaf j)
    (hc : 0 < c) (he : 0 < ε) (hχ : 0 ≤ χ) (hu : χ ≤ 1)
    (hv : 2*V ≤ a) (hb : (3:ℝ)^(T.zone ∪ box R).card ≤ c * exp a) :
    ∀ᶠ i in atTop, ∃ hi : j < depth i, ∀ {T₀ : Type} {N₀ m₁ : ℕ} {τ₁ : ℝ}
      {G₁ : Shield.Lattice.Mesh T₀ R₁ m₁} {π₀ : ScaleMap G₁ τ₁ r₀} {M : Layout T₀}
      {q : T₀ → Spot ((region L₀ (Λ i)).grow (depth i+1)) s.length} (g : Room q G₁ π₀ M)
      (E : Epoch _ q M N₀ (depth i) d)
      (hz : ∀ z ∈ T.zone ∪ box R, (depth i + 1,z) ∈ ((region L₀ (Λ i)).grow (depth i+1)).nodes),
      depth i ≤ N₀ → (∀ I : Finset T₀, (I.filter fun v => M.level v < M.pivot).card ≤ V) →
      2*M.width*a+d ≤ j →
      Certificate g E hz a c ε (Target L₀ (Λ i) ρ.kernel K price₀ (fun _ hx => hx) hi
        (sensor_pos (regroup U₀ m) (normalizedLaw Q) ((L₀).grow (j+1)).leaf) χ) →
      Tables hν t (r₁ i) price₀ g E hz c ε χ := by
  have hh := observed p σ h ht R N depth ρ.kernel K hd hp
  filter_upwards [hd.eventually (eventually_gt_atTop j),
    available p σ h ht R N depth K hν t hχ hu j a c ε] with i hi hr
  refine ⟨hi,?_⟩
  intro T₀ N₀ m₁ τ₁ G₁ π₀ M q g E hz hk hf hj ht'
  exact ready hh hr Experiment.Layout.forest_separate hk
    (unpriced p σ h ht R N depth K ρ i) hf hc he hu hv hb hj ht'

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
