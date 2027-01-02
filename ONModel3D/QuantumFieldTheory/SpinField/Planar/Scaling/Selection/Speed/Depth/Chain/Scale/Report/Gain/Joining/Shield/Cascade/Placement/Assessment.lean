module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Read.Shelf
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Upper

/-! Use one upper comparison for all simultaneous tests of the same stopped alphabet, after the actual restart is deep enough. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Pixels)
open Experiment.Reading (regroup)
open Frontier.Letter
open Frontier.Letter.Physical
open Physical.Stationary (Interior mean)
open Physical.Stationary.Measured (Shallow Compared request slack allowance names_bound)
open Physical.TreeLaw (charts areas samples privateRows chartPrice Rules)
open Physical.Ancestor (names)
open Shield.Zoom (Cluster)
open Real (exp log)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {P : Reference.Sensor (Field 2) B}
    {T : Translation.Tilt (Word B m)} {τ δ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (s N : ℕ) (K : Rules B m)
    {r l d₀ extra : ℕ} {κ χ B₀ r₀ y C γ ε z : ℝ}

local notation "L₀" => charts T s N
local notation "Λ" => areas p s id T
local notation "w" => samples p σ h ht s N id
local notation "v₀" => privateRows p σ h ht s N id ρ.kernel K

set_option maxHeartbeats 1800000 in
theorem assessment (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (hp : T.base = (regroup P m).draw Q)
    (h₀ : ∀ x, Tendsto (fun i => (w i).moment ν ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T.base (L₀).leaf x)))
    (hup : Shallow L₀ Q P ρ.kernel K (chartPrice h ht s N) r κ χ B₀ r₀ y d₀ extra)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ u v, κ ≤ (ρ.kernel u).mass v)
    (hr : Initial.Margin d₀ C B₀ γ y r₀) (hc : exp r₀ ≤ 3/2)
    (A : Finset (L₀).Index) (ha : ∀ x ∈ A, ∃ u, x = Sum.inr u)
    (hd : (A : Set (L₀).Index).Pairwise fun i j => Disjoint (below L₀ i) (below L₀ j))
    (hi : Physical.Stationary.Interior A r) (hl : 1 ≤ l) (hg : Cluster L₀ 0 0 A l)
    (hz : 0 ≤ z) (hn : ((names L₀ 0 l A).card:ℝ)+extra+1 ≤ C*z)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, Meter (L := L₀) ((v₀ i).restart t (chartPrice h ht s N) i hν).weight.law
      (fun x => extract (L := Window.region L₀ (Λ i)) b
        (((Window.region L₀ (Λ i)).embedding i).project b x.2))
      P Q ρ.kernel A γ χ z ε := by
  filter_upwards [TreeLaw.shelf p σ h ht s N id K hν t hp h₀ A ha hε] with i hi₀ g hg₀
  obtain ⟨hv,he⟩ := hup.compare t Experiment.Layout.forest_separate hl hg ha hd hi
    hκ hu hk hr hc hz hn g hg₀
  exact ⟨hv,_,hi₀ g hg₀,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
