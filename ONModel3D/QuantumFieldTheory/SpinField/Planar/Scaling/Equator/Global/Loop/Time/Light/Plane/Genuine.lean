module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat

/-! # The genuine whole-plane realization of the physical Hilbert space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

open Ultra Complex

variable (hν : IsFreeBoundaryState betaChi ν)
  {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {t : ℕ → ℝ} (ht : Tendsto t U atTop)

def pullWhole :
    Hilbert hν (nested_le U hW) ht →L[ℂ] Ultra.Space U (family ν) :=
  (embed hν (nested_le U hW)).toContinuousLinearMap.adjoint.comp
    (realize hν (nested_le U hW) ht).toContinuousLinearMap

theorem embed_pullWhole (x : Hilbert hν (nested_le U hW) ht) :
    embed hν (nested_le U hW) (pullWhole hν hW ht x) = realize hν (nested_le U hW) ht x := by
  let J := embed hν (nested_le U hW)
  obtain ⟨y,hy⟩ := realize_range hν hW ht x
  change J y = realize hν (nested_le U hW) ht x at hy
  change J (J.toContinuousLinearMap.adjoint (realize hν (nested_le U hW) ht x)) = _
  rw [← hy]
  congr 1
  exact congrArg (fun C : Ultra.Space U (family ν) →L[ℂ] Ultra.Space U (family ν) => C y)
    J.adjoint_comp_self

/-- The canonical realization on the ultraproduct of genuine whole-plane Hilbert spaces. -/
def toWhole : Hilbert hν (nested_le U hW) ht →ₗᵢ[ℂ] Ultra.Space U (family ν) where
  toLinearMap := (pullWhole hν hW ht).toLinearMap
  norm_map' x := by
    change ‖pullWhole hν hW ht x‖ = ‖x‖
    rw [← (embed hν (nested_le U hW)).norm_map,embed_pullWhole,LinearIsometry.norm_map]

theorem embed_toWhole (x : Hilbert hν (nested_le U hW) ht) :
    embed hν (nested_le U hW) (toWhole hν hW ht x) = realize hν (nested_le U hW) ht x :=
  embed_pullWhole hν hW ht x

theorem toWhole_origin :
    toWhole hν hW ht (origin hν (nested_le U hW) ht) = vector U (vacuum ν) := by
  apply (embed hν (nested_le U hW)).injective
  rw [embed_toWhole,realize_origin,embed_vacuum]

theorem toWhole_heat {s : ℝ} (hs : 0 < s) (x : Hilbert hν (nested_le U hW) ht) :
    toWhole hν hW ht (time hν (nested_le U hW) ht ((s:ℂ)*I) x) =
      operator U (wholePower (step hν) (step_norm hν) (count t s)) (toWhole hν hW ht x) := by
  apply (embed hν (nested_le U hW)).injective
  rw [embed_toWhole,← clock_embed hν (nested_le U hW) ht hs,embed_toWhole,
    realize_time hν (nested_le U hW) ht (by simpa using hs.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
