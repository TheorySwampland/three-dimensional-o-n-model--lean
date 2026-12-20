module

public import ONModel3D.StatisticalMechanics.Lateral.Stationary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! Normal limits for critical Gibbs laws with two independent in-plane
periods. The original law is identified assuming the additional
subarea estimate of os/vector/surface.md, lines 3–10 and 90–96. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {u v : Site} {k : Fin 3}

theorem normal_limit_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hg : IsGibbsState β μ) (hi : LinearIndependent ℤ ![u,v])
    (ha : translate u μ = μ) (hb : translate v μ = μ) (hu : u k = 0) (hv : v k = 0) :
    Tendsto (fun z : ℤ => translate (Pi.single k z) μ) cofinite (𝓝 (isotropicState N β)) :=
  normal_limit hβ hg (fun _ ht hs => stationary_eq_isotropic_of_zero hβ hz ht hs)
    (isotropicState_spec N β).2.1 (zeroPhase_all N β hβ hz).2 hi ha hb hu hv

theorem critical_normal_limit (hN : 2 ≤ N.val)
    (hg : IsGibbsState (criticalBeta N) μ) (hi : LinearIndependent ℤ ![u,v])
    (ha : translate u μ = μ) (hb : translate v μ = μ) (hu : u k = 0) (hv : v k = 0) :
    Tendsto (fun z : ℤ => translate (Pi.single k z) μ) cofinite
      (𝓝 (isotropicState N (criticalBeta N))) :=
  normal_limit_of_zero (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hg hi ha hb hu hv

theorem eq_of_zero_of_subarea (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hg : IsGibbsState β μ) (hi : LinearIndependent ℤ ![u,v])
    (ha : translate u μ = μ) (hb : translate v μ = μ)
    (he : Tendsto (fun L : ℕ => entropy β (box L) μ (isotropicState N β) /
      (L:ℝ)^2) atTop (𝓝 0)) : μ = isotropicState N β :=
  eq_of_subarea hβ hg (fun _ ht hs => stationary_eq_isotropic_of_zero hβ hz ht hs)
    (isotropicState_spec N β).2.1 (zeroPhase_all N β hβ hz).2 hi ha hb he

theorem critical_eq_of_subarea (hN : 2 ≤ N.val)
    (hg : IsGibbsState (criticalBeta N) μ) (hi : LinearIndependent ℤ ![u,v])
    (ha : translate u μ = μ) (hb : translate v μ = μ)
    (he : Tendsto (fun L : ℕ => entropy (criticalBeta N) (box L) μ
      (isotropicState N (criticalBeta N)) / (L:ℝ)^2) atTop (𝓝 0)) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_zero_of_subarea (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hg hi ha hb he

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
