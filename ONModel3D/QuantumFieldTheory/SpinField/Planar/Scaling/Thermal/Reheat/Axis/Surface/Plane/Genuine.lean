module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Action

/-! Every vector in the physical vacuum sector belongs to the
whole-plane image. The inverse is an isometry preserving the
vacuum and the strictly positive heat flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Complex
open Light.Plane (nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

theorem physical_core : physical b (nested_le U hW) ht ≤ core b (nested_le U hW) t :=
  physical_of_rows b hW ht fun _ i _ hX x => ⟨_,Edge.row_strong (b i) hW hX x⟩

theorem realize_range (x : Hilbert b (nested_le U hW) ht) :
    realize b (nested_le U hW) ht x ∈ LinearMap.range (embed b (nested_le U hW)).toLinearMap :=
  physical_core b hW ht (inject_mem b _ ht x)

def pullWhole :
    Hilbert b (nested_le U hW) ht →L[ℂ] Ultra.Space U (family b) :=
  (embed b (nested_le U hW)).toContinuousLinearMap.adjoint.comp
    (realize b (nested_le U hW) ht).toContinuousLinearMap

theorem embed_pullWhole (x : Hilbert b (nested_le U hW) ht) :
    embed b (nested_le U hW) (pullWhole b hW ht x) = realize b (nested_le U hW) ht x := by
  let J := embed b (nested_le U hW)
  obtain ⟨y,hy⟩ := realize_range b hW ht x
  change J y = realize b (nested_le U hW) ht x at hy
  change J (J.toContinuousLinearMap.adjoint (realize b (nested_le U hW) ht x)) = _
  rw [← hy]
  congr 1
  exact congrArg (fun C : Ultra.Space U (family b) →L[ℂ] Ultra.Space U (family b) => C y)
    J.adjoint_comp_self

/-- The canonical realization on the ultraproduct of genuine whole-plane Hilbert spaces. -/
def toWhole : Hilbert b (nested_le U hW) ht →ₗᵢ[ℂ] Ultra.Space U (family b) where
  toLinearMap := (pullWhole b hW ht).toLinearMap
  norm_map' x := by
    change ‖pullWhole b hW ht x‖ = ‖x‖
    rw [← (embed b (nested_le U hW)).norm_map,embed_pullWhole,LinearIsometry.norm_map]

theorem embed_toWhole (x : Hilbert b (nested_le U hW) ht) :
    embed b (nested_le U hW) (toWhole b hW ht x) = realize b (nested_le U hW) ht x :=
  embed_pullWhole b hW ht x

theorem toWhole_origin :
    toWhole b hW ht (origin b (nested_le U hW) ht) = vector U (vacuum b) := by
  apply (embed b (nested_le U hW)).injective
  rw [embed_toWhole,realize_origin,embed_vacuum]

theorem toWhole_heat {s : ℝ} (hs : 0 < s) (x : Hilbert b (nested_le U hW) ht) :
    toWhole b hW ht (time b (nested_le U hW) ht ((s:ℂ)*I) x) =
      operator U (wholePower b (count t s)) (toWhole b hW ht x) := by
  apply (embed b (nested_le U hW)).injective
  rw [embed_toWhole,← clock_embed b (nested_le U hW) ht hs,embed_toWhole,
    realize_time b (nested_le U hW) ht (by simpa using hs.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
