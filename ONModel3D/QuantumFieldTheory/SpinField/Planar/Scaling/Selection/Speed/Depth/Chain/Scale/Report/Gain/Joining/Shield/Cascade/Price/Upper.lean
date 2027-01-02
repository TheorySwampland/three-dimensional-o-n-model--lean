module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Requests

/-! Apply the measured comparison to one entire antichain. Several shells can be tested by a single function of all the stopped letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Critical Shield.Zoom
open Experiment.Reading (regroup)
open TreeLaw (Rules topRule markedValue stops)
open Physical.Ancestor (names)
open Initial (Margin)
open Real (exp)
open scoped Classical

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {P₀ : Reference.Sensor (Field 2) B} {μ : ProbabilityMeasure (Field 2)}
    {K : Rules B m} {price : Experiment.PricesAt B m L.leaf}
    {s ℓ N l extra d : ℕ} {γ κ χ C r y z B₀ : ℝ}

theorem Shallow.compare (h : Shallow L μ P₀ ρ.kernel K price s κ χ B₀ r y d extra)
    (t : Balance.Track B ρ J b G) (hl : L.Separate)
    (he : 1 ≤ l) (hp : Cluster L ℓ N A l)
    (ha : ∀ x ∈ A, ∃ w, x = Sum.inr w)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))
    (hi : Interior A s)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w v, κ ≤ (ρ.kernel w).mass v)
    (hr : Margin d C B₀ γ y r) (hc : exp r ≤ 3/2)
    (hz : 0 ≤ z) (hn : ((names L ℓ l A).card + extra : ℝ) + 1 ≤ C*z)
    (g : (↥A → B) → ℝ) (hg : ∀ v, g v ∈ Set.Icc (0:ℝ) 1) :
    let v := mean P₀ μ ρ.kernel A g
    let x := markedValue μ (regroup P₀ m) ρ.kernel K price (g ∘ stops A ha)
    v ∈ Set.Icc (0:ℝ) 1 ∧ |x-v| ≤ γ * exp z * v^χ := by
  have hq := TreeLaw.base P₀ μ hl t ha hd hκ hu hk
  have hh := h he hp ha hd hi g hg
  dsimp only
  rw [mean,hq.table] at hh ⊢
  refine ⟨⟨Law.mean_nonneg _ (fun i => (hg i).1),?_⟩,
    hh.cost hr hz (by rw [Nat.cast_add]; exact hn) hc hq hg⟩
  exact (Law.mean_mono _ (fun i => (hg i).2)).trans_eq (Law.mean_const _ 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured
end
