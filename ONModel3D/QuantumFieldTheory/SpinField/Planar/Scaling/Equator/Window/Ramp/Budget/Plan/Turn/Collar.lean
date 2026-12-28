module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Launch

/-! The same local free reference supplies the projection for each
active center. Only the stability of the retained private readings
remains to be checked against the white precision bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter Finset StatisticalMechanics MeasureTheory Scale
open NonGaussian (betaChi)
open LayerBridge.Surface (InRegion)
open Trial.Relay (TrialThreshold FreeExterior)
open Trial.Substitute (remain)

variable {ν μ : State} {R j : ℕ} {N α C U K : ℝ} {t : Grid ν R N}
    {c : Site} {S V J P : Finset Site} {g : Gap c R S}

theorem Grid.Visit.project (q : t.Visit (t.U g J))
    (hk : 1 ≤ K)
    (hu : TrialThreshold t.α t.C (4*t.C*K) N (step t.J))
    (h : Trial.Relay.Collar.Ready ν t.α t.C K (step t.J) N)
    (hw : 1/g.width ≤ N^t.β)
    (hμ : InRegion betaChi V μ) (he : FreeExterior μ V)
    (hv : J ∪ t.W g J ∪ P ⊆ V) :
    q.Projection μ := by
  have hi := subset_union_right.trans (subset_union_left.trans hv)
  exact ⟨_,K,hk,hu,h (t.resolution.level t.stop q.active)
    (he.mono ((q.reference_inside hw).trans hi))
    q.reference_neighbors (q.enclosed J) (hμ q.T ((q.inside_T hw).trans hi))⟩

theorem regular_of_collar (ha : 0 < α) (hh : 0 < step j)
    (hk : 1 ≤ K)
    (hc : ∀ᶠ N : ℝ in atTop, Trial.Relay.Collar.Ready ν α C K (step j) N)
    (hs : ∀ᶠ N : ℝ in atTop, ∀ {R : ℕ} {c : Site} {S J V P : Finset Site}
      {μ : State} {B X Z : ℝ} {Y₀ Y : Panel} (t : Grid ν R N) (g : Gap c R S),
      t.α = α → t.C = C → t.J = j → t.Prepared U B →
      1/g.width ≤ N^t.β → InRegion betaChi V μ →
      J ∪ t.W g J ∪ P ⊆ V → Disjoint P (t.W g J) →
      0 < X → 2*Z/X ≤ U * whitePrice ν t.α R t.r →
      Bridge.Limited (Bridge.tags Y₀ ∪ Bridge.tags Y) (2*Z) →
      (∀ d ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, d.1 ∈ V) →
      ∀ q : t.Visit (t.U g J), q.Stability μ X V (remain Y₀ Y q.cut)) :
    Regular ν α C j U := by
  filter_upwards [Trial.Relay.eventually_trial ha hh C (4*C*K),hc,hs] with N hu hv hs
  intro R c S J V P μ B X Z Y₀ Y t g ha hc hj p hw hμ he hV hp hx hz hl h₀ hy q
  obtain ⟨hL,hD⟩ := limited hz h₀ hy (subset_union_right.trans (subset_union_left.trans hV))
  refine ⟨q.project hk ?_ ?_ hw hμ he hV,hs t g ha hc hj p hw hμ hV hp hx hl hL hD q⟩
  · rw [ha,hc,hj]
    exact hu
  rw [ha,hc,hj]
  exact hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
