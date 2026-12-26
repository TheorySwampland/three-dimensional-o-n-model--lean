module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Change

/-! The joint layer law in the stationary product measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory

variable {N L : ℕ+} {n m k : ℕ} {β : ℝ} [NeZero n]

theorem stationary (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k) :
    MeasurePreserving (read m) (law N L β n)
      ((Facing.independent N L β).withDensity
        (fun z => ENNReal.ofReal (stationaryDensity β m k z))) := by
  rw [← density_change N L β m k]
  exact prior N L hβ hm hk hn

theorem integral_stationary (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {F : Layer N L × Layer N L → ℝ} (hF : Measurable F) :
    (∫ σ, F (read m σ) ∂law N L β n) =
      ∫ z, F z * stationaryDensity β m k z ∂Facing.independent N L β :=
  test_density (stationary N L hβ hm hk hn) (continuous_stationaryDensity N L β m k).measurable
    (fun z => (stationaryDensity_pos hβ hm hk z).le) hF

theorem event_stationary (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {S : Set (Layer N L × Layer N L)} (hS : MeasurableSet S) :
    (law N L β n).real (read m ⁻¹' S) =
      ∫ z in S, stationaryDensity β m k z ∂Facing.independent N L β :=
  event_density (stationary N L hβ hm hk hn)
    ((continuous_stationaryDensity N L β m k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun z => (stationaryDensity_pos hβ hm hk z).le) hS

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
