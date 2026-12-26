module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Density
import Mathlib.Tactic

/-! Two-layer marginal relative to the independent product spin laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory

variable {N L : ℕ+} {n m k : ℕ} {β : ℝ} [NeZero n]

theorem prior (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k) :
    MeasurePreserving (read m) (law N L β n)
      (((Vacuum.law N L).prod (Vacuum.law N L)).withDensity
        (fun z => ENNReal.ofReal (priorDensity β m k z))) := by
  have hc := continuous_priorDensity N L β m k
  exact preserving_density (continuous_read N L n m).measurable hc.measurable
    (fun z => (priorDensity_pos hβ hm hk z).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ hF => prior_test hβ hm hk hn hF)

theorem integral_prior (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {F : Layer N L × Layer N L → ℝ} (hF : Measurable F) :
    (∫ σ, F (read m σ) ∂law N L β n) =
      ∫ z, F z * priorDensity β m k z ∂(Vacuum.law N L).prod (Vacuum.law N L) :=
  test_density (prior N L hβ hm hk hn) (continuous_priorDensity N L β m k).measurable
    (fun z => (priorDensity_pos hβ hm hk z).le) hF

theorem event_prior (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {S : Set (Layer N L × Layer N L)} (hS : MeasurableSet S) :
    (law N L β n).real (read m ⁻¹' S) =
      ∫ z in S, priorDensity β m k z ∂(Vacuum.law N L).prod (Vacuum.law N L) :=
  event_density (prior N L hβ hm hk hn)
    ((continuous_priorDensity N L β m k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun z => (priorDensity_pos hβ hm hk z).le) hS

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
