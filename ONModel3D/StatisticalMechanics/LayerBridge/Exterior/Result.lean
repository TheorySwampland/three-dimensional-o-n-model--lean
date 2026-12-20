module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Axis
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Gaussian
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Result

/-! At and below the critical point, mutual information and every
conditional single-site polynomial gradient energy are subarea, with
no rate hypothesis on the buffer. See os/vector/surface.md, lines 98–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram XY.Current

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ} {C : ℝ}

open Surface PolynomialField LayerChain
open scoped ENNReal
variable {w : ℕ → ℕ}

theorem critical_information (hN : 2 ≤ N.val) (hw : Tendsto w atTop atTop)
    (Y : ℕ → Type*) [∀ L, MeasurableSpace (Y L)] :
    Tendsto (fun L => maxInformation N (criticalBeta N) L (w L) (Y L) / (L:ℝ≥0∞)^2)
      atTop (𝓝 0) :=
  tendsto_information (critical_subarea hN) hw Y

theorem gradient_of_zero (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0)
    (hQ : IsPolynomial Q) (hw : Tendsto w atTop atTop) :
    ConditionalEnergy β hQ.continuous w := by
  have ht := (zeroPhase_all N β hβ hm).1.tendsto_torus
    (p := dyadicProjection) tendsto_const_nhds eventually_injOn_dyadic
  obtain ⟨C,hc,h⟩ := gradient_limit hQ hβ ht
  exact h.conditionalEnergy hc hQ.continuous (isotropicState_spec N β).2.1
    (subarea_of_zero hN hβ hm) hw

theorem gradient (hN : 2 ≤ N.val) (hβ : 0 < β) (hb : β ≤ criticalBeta N)
    (hQ : IsPolynomial Q) (hw : Tendsto w atTop atTop) :
    ConditionalEnergy β hQ.continuous w :=
  gradient_of_zero hN hβ (zero_of_le_critical_of_two_le hN hβ hb) hQ hw

theorem critical_gradient (hN : 2 ≤ N.val) (hQ : IsPolynomial Q)
    (hw : Tendsto w atTop atTop) :
    ConditionalEnergy (criticalBeta N) hQ.continuous w :=
  gradient hN (criticalBeta_pos N) le_rfl hQ hw

theorem critical_axis (hN : 2 ≤ N.val) (hQ : IsPolynomial Q) (k : Fin 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ μ : ProbabilityMeasure (SpinConfiguration N),
      IsGibbsState (criticalBeta N) μ → translate (Pi.single k 1) μ = μ →
        energy (face k L) (mean μ Q) ≤ ε * (L:ℝ) :=
  axis_estimate hQ.continuous (critical_gradient hN hQ tendsto_id) k hε

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
