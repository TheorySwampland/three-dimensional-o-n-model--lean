module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Stationary
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Count
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Volume
public import ONModel3D.StatisticalMechanics.Lateral.Result

/-! Subarea relative entropy for arbitrary Gibbs laws and for large
finite neighborhoods. Two independent integral periods, with no
restriction to a coordinate plane, now suffice for uniqueness.
See os/vector/surface.md, lines 3–96. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {ρ : State N β}
open Lateral

variable {μ ν : ProbabilityMeasure (SpinConfiguration N)} {u v : Site}

theorem subarea_of_zero (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) : Subarea N β := by
  have hi := isotropicState_spec N β
  let π : State N β := ⟨isotropicState N β,hi.2.1⟩
  refine subarea_of_charge hβ.le fun k =>
    smallCharge_of_stationary (ρ := π) (zeroPhase_all N β hβ hm).2 hi.1 ?_ hβ.le ?_
  · exact fun _ hg ht => Marginal.eq_of_two_axes_of_zero hN hβ hm hg ht
  · exact fun _ he => stationary_charge hN hβ hm k he

theorem subarea (hN : 2 ≤ N.val) (hβ : 0 < β) (hb : β ≤ criticalBeta N) :
    Subarea N β :=
  subarea_of_zero hN hβ (zero_of_le_critical_of_two_le hN hβ hb)

theorem critical_subarea (hN : 2 ≤ N.val) : Subarea N (criticalBeta N) :=
  subarea hN (criticalBeta_pos N) le_rfl

theorem critical_entropy (hN : 2 ≤ N.val) {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun L => worst N (criticalBeta N) L (w L) / (L:ℝ)^2) atTop (𝓝 0) :=
  tendsto_worst N _ (critical_subarea hN) hw

theorem rare_of_zero (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    {S : Set (State N β)} (hc : IsCompact S) (hn : ∀ μ ∈ S, μ.val ≠ isotropicState N β) :
    Rare S :=
  (subarea_of_zero hN hβ hm).rare (ρ := ⟨_,(isotropicState_spec N β).2.1⟩) hβ
    (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hm ht hg) (zeroPhase_all N β hβ hm).2
    hc (fun hx => hn _ hx rfl)

theorem critical_rare (hN : 2 ≤ N.val) (F : C(SpinConfiguration N,ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    Rare {μ : State N (criticalBeta N) |
      δ ≤ |(∫ σ, F σ ∂μ.val.toMeasure) -
        ∫ σ, F σ ∂(isotropicState N (criticalBeta N)).toMeasure|} := by
  have hβ := criticalBeta_pos N
  have hm := zero_at_critical_of_two_le hN
  exact (critical_subarea hN).rare_deviation (ρ := ⟨_,(isotropicState_spec N _).2.1⟩) hβ
    (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hm ht hg) (zeroPhase_all N _ hβ hm).2 F hδ

theorem eq_of_periods_of_zero (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (hg : IsGibbsState β μ)
    (hi : LinearIndependent ℤ ![u,v]) (ha : translate u μ = μ) (hb : translate v μ = μ) :
    μ = isotropicState N β :=
  eq_of_zero_of_subarea hβ hm hg hi ha hb
    ((subarea_of_zero hN hβ hm).tendsto_gibbs hg (isotropicState_spec N β).2.1)

theorem eq_of_periods (hN : 2 ≤ N.val) (hβ : 0 < β) (hc : β ≤ criticalBeta N)
    (hg : IsGibbsState β μ) (hi : LinearIndependent ℤ ![u,v])
    (ha : translate u μ = μ) (hb : translate v μ = μ) :
    μ = isotropicState N β :=
  eq_of_periods_of_zero hN hβ (zero_of_le_critical_of_two_le hN hβ hc) hg hi ha hb

theorem critical_eq_of_periods (hN : 2 ≤ N.val)
    (hg : IsGibbsState (criticalBeta N) μ) (hi : LinearIndependent ℤ ![u,v])
    (ha : translate u μ = μ) (hb : translate v μ = μ) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_periods hN (criticalBeta_pos N) le_rfl hg hi ha hb

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
