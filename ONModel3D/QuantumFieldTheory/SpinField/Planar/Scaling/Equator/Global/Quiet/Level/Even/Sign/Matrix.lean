module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Bit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Action

/-! Invariance of the reduced density matrices follows by summing over the complemented exterior pattern. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open MeasureTheory StatisticalMechanics Filter UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Plane (Bit data word measurable_word)
open Equator.Plane.Bridge (Row hit measurable_hit)
open Recovery.Plane.Cone.Position (entry)
open Loop.Time.Light.Wave (restrictBits)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {s t u : Finset Bit}

include hν

private theorem joint (x : Row s) (y : Row t) :
    (data ν).toMeasure.real (cylinder (row s x) ∩ cylinder (row t y)) =
      (data ν).toMeasure.real (cylinder x ∩ cylinder y) := by
  rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,measureReal_def,
    Measure.map_apply measurable_word ((measurableSet_cylinder _).inter (measurableSet_cylinder _)),
    Measure.map_apply measurable_word ((measurableSet_cylinder _).inter (measurableSet_cylinder _)),
    Set.preimage_inter,Set.preimage_inter]
  change (ν.toMeasure (hit (row s x) ∩ hit (row t y))).toReal =
    (ν.toMeasure (hit x ∩ hit y)).toReal
  rw [hit_map,hit_map,← Set.preimage_inter,(preserving hν).measure_preimage
    ((measurable_hit x).inter (measurable_hit y)).nullMeasurableSet]

private theorem local_matrix (x y : Row s) :
    localState (data ν) s (row s x) (row s y) = localState (data ν) s x y := by
  apply tendsto_nhds_unique (tendsto_reduction_apply (data ν) (row s x) (row s y))
  refine (tendsto_reduction_apply (data ν) x y).congr fun t => ?_
  rw [reduction_apply,reduction_apply]
  symm
  rw [← Equiv.sum_comp (row (t \ s))]
  simp only [joint hν]

omit hν in
private theorem restricted (h : s ⊆ u) (x : Row u) :
    restrictBits h (row u x) = row s (restrictBits h x) := rfl

theorem entry_map (hs : s ⊆ u) (ht : t ⊆ u) (x y : Row s) (a b : Row u) :
    entry ν hs ht (row s x) (row s y) (row u a) (row u b) = entry ν hs ht x y a b := by
  simp only [entry,restricted,Equiv.apply_eq_iff_eq,local_matrix hν]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
