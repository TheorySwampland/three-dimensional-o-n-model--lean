module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Torus

/-! Positivity of all tables, large-charge/orderhit.md. On a torus each
table is a mixture of moments of ferromagnetic XY models, and the periodic
states converge to the boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped Topology
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.Critical.Charge.Needle

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem torus_nonneg {T : Type} [AddCommGroup T] [Fintype T] (h : i ≠ j) (hβ : 0 ≤ β)
    (π : Site →+ T) (P M : Multiset Site) : 0 ≤ table i j (torusState N β π) P M := by
  rw [table_torus h]
  exact integral_nonneg fun u => mul_nonneg (mul_nonneg (density_nonneg β π u)
    (mul_nonneg (radii_nonneg π u P) (radii_nonneg π u M)))
      (XY.fourier_nonneg _ (phaseCoupling_nonneg hβ π u) _)

/-- The cubic dyadic tori converge to a boundary state. -/
theorem torus_limit (hν : BoundaryState β ν) :
    Tendsto (fun k => torusState N β (dyadicProjection k)) atTop (𝓝 ν) :=
  tendsto_torus_of_stationary_unique hν.unique tendsto_const_nhds eventually_injOn_dyadic

theorem table_limit (hν : BoundaryState β ν) (i j : Fin N) (P M : Multiset Site) :
    Tendsto (fun k => table i j (torusState N β (dyadicProjection k)) P M) atTop
      (𝓝 (table i j ν P M)) := tendsto_table (torus_limit hν) i j P M

theorem table_nonneg (h : i ≠ j) (hν : BoundaryState β ν) (P M : Multiset Site) :
    0 ≤ table i j ν P M :=
  ge_of_tendsto (table_limit hν i j P M)
    (Eventually.of_forall fun _ => torus_nonneg h hν.pos.le _ P M)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
