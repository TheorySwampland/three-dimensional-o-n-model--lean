module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation

/-! Conditional independence given a shrinking asymmetric rectangular
shell. The argument only needs the total width to be positive, so
a shell lying on just one side of the boundary is allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info info_le info_mono)
open Block.Placement (inside outside)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {u v : Point 2} (hw : ∀ j, u j < v j)
    {r s : ℕ → ℝ}

include hν hS ha h hμ

theorem shell (u v : Point 2) {r s : ℝ} (hp : 0 < r + s) :
    Conditional μ (insideAt u v r) (outsideAt u v s) (band u v r s) :=
  of_closed hν hS ha h hμ (outsideAt_open _ _ _).isClosed_compl
    (insideAt_open _ _ _).isClosed_compl (sides_disjoint hp)
    (band_compl _ _ _ _) (insideAt_subset _ _ _) (outsideAt_subset _ _ _)

include hw

theorem shrinking (hr : Antitone r) (hs : Antitone s)
    (hr' : Tendsto r atTop (𝓝 0)) (hs' : Tendsto s atTop (𝓝 0))
    (hp : ∀ n, 0 < r n + s n) :
    Markov μ.toMeasure (info (inside u v)) (info (outside u v))
      (⨅ n, info (band u v (r n) (s n))) := by
  refine limit (A := fun n => insideAt u v (r n)) (B := fun n => outsideAt u v (s n))
    (C := fun n => insideAt u v (-s n)) (D := fun n => outsideAt u v (-r n))
    (W := fun n => band u v (r n) (s n))
    (fun _ _ h => band_mono (hr h) (hs h)) (fun n => shell hν hS ha h hμ u v (hp n))
    (inside_limit hν hS ha h hμ hw hr') (outside_limit hν hS ha h hμ hw hs')
    (inside_limit hν hS ha h hμ hw ?_) (outside_limit hν hS ha h hμ hw ?_)
    (fun _ => Set.inter_subset_left) (fun _ => Set.inter_subset_right)
  · simpa only [neg_zero] using hs'.neg
  simpa only [neg_zero] using hr'.neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
