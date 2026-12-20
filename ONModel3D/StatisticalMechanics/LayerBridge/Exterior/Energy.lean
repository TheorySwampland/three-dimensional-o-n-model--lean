module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Information
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Reading
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Control

/-! The bound for any exterior data is deterministic, with the same
constant before and after conditioning. See os/vector/surface.md,
lines 107–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram XY.Current

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ} {C : ℝ}

open Surface QuantumFieldTheory.SpinField.Critical.Tail.Joining

variable {L w : ℕ}

theorem GradientBound.le_worst (h : GradientBound ν Q C) (hc : 0 < C)
    (hQ : Continuous Q) (hν : IsGibbsState β ν)
    (hμ : InRegion β (box (L+w)) μ) :
    energy (box L) (mean μ Q) ≤ 2 * C * worst N β L w := by
  have hi := box_mono (Nat.le_add_right L w)
  exact (h.energy_le hc hQ (hμ _ hi).window (resamplesWindow_of_gibbs hν _)).trans
    (mul_le_mul_of_nonneg_left (entropy_le_worst hμ (inRegion_of_gibbs hν _)) (by positivity))

theorem GradientBound.conditional (h : GradientBound ν Q C) (hc : 0 < C)
    (hQ : Continuous Q) (hν : IsGibbsState β ν) (hμ : IsGibbsState β μ)
    {m : MeasurableSpace (SpinConfiguration N)} (hm : m ≤ outside N (box (L+w))) :
    letI : MeasurableSpace (SpinConfiguration N) := MeasurableSpace.pi
    ∀ᵐ σ ∂μ.toMeasure, energy (box L) (fun x => μ.toMeasure[⇑(atSite hQ x) | m] σ) ≤
      2 * C * worst N β L w :=
  condExp_energy_le hμ hm hQ fun σ => h.le_worst hc hQ hν (region_kernel β _ σ)

/-- The same sequence bounds all laws and all exterior records.
The exceptional null set may depend on the law and the record. -/
def ConditionalEnergy (β : ℝ) (hQ : Continuous Q) (w : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℝ, Tendsto (fun L => a L / (L:ℝ)^2) atTop (𝓝 0) ∧
    ∀ L, (∀ μ, InRegion β (box (L+w L)) μ → energy (box L) (mean μ Q) ≤ a L) ∧
      ∀ μ, IsGibbsState β μ → ∀ m : MeasurableSpace (SpinConfiguration N),
        m ≤ outside N (box (L+w L)) →
          letI : MeasurableSpace (SpinConfiguration N) := MeasurableSpace.pi
          ∀ᵐ σ ∂μ.toMeasure, energy (box L) (fun x => μ.toMeasure[⇑(atSite hQ x) | m] σ) ≤ a L

theorem GradientBound.conditionalEnergy (h : GradientBound ν Q C) (hc : 0 < C)
    (hQ : Continuous Q) (hν : IsGibbsState β ν) (hs : Subarea N β)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ConditionalEnergy β hQ u := by
  refine ⟨fun L => 2*C*worst N β L (u L),?_,fun L =>
    ⟨fun _ hμ => h.le_worst hc hQ hν hμ,fun _ hμ _ hm => h.conditional hc hQ hν hμ hm⟩⟩
  simpa only [mul_div_assoc,mul_zero] using (tendsto_worst N β hs hu).const_mul (2*C)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
