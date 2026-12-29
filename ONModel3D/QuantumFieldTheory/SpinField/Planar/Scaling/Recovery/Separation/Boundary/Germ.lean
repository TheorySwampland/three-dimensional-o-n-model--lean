module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
public import Mathlib.Topology.MetricSpace.Thickening

/-! Boundary information from arbitrarily small open neighbourhoods.
Positive widths tending to zero suffice, with no monotonicity requirement
for this identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open Strong.Magnetic (info info_le info_mono)
open scoped Topology

/-- The magnetic germ of a set, observed from both sides. -/
@[instance_reducible] def germ (K : Set (Point 2)) : MeasurableSpace (Field 2) :=
  ⨅ d : ℝ, ⨅ _ : 0 < d, info (Metric.thickening d K)

/-- The same intersection when only points in the region U are observed. -/
@[instance_reducible] def sideGerm (K U : Set (Point 2)) : MeasurableSpace (Field 2) :=
  ⨅ d : ℝ, ⨅ _ : 0 < d, info (Metric.thickening d K ∩ U)

variable {K U : Set (Point 2)} {r : ℕ → ℝ} {d : ℝ}

theorem germ_le (hd : 0 < d) : germ K ≤ info (Metric.thickening d K) :=
  iInf_le_of_le d (iInf_le _ hd)

theorem sideGerm_le (hd : 0 < d) : sideGerm K U ≤ info (Metric.thickening d K ∩ U) :=
  iInf_le_of_le d (iInf_le _ hd)

theorem germ_eq (K : Set (Point 2)) (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    germ K = ⨅ n, info (Metric.thickening (r n) K) := by
  refine le_antisymm (le_iInf fun n => germ_le (hp n)) (le_iInf fun d => le_iInf fun hd => ?_)
  obtain ⟨n,hn⟩ := (hr.eventually_lt_const hd).exists
  exact iInf_le_of_le n (info_mono (Metric.thickening_mono hn.le K))

theorem sideGerm_eq (K U : Set (Point 2)) (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    sideGerm K U = ⨅ n, info (Metric.thickening (r n) K ∩ U) := by
  refine le_antisymm (le_iInf fun n => sideGerm_le (hp n)) (le_iInf fun d => le_iInf fun hd => ?_)
  obtain ⟨n,hn⟩ := (hr.eventually_lt_const hd).exists
  exact iInf_le_of_le n (info_mono (Set.inter_subset_inter
    (Metric.thickening_mono hn.le K) (Set.Subset.refl U)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
end
