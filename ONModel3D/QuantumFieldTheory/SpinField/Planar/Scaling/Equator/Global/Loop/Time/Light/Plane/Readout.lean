module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Invariant

/-! # The physical representation and single compression of a lattice observable -/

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
open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def inclusion : physical hν hv ht →ₗᵢ[ℂ] (clock hν t).regular V :=
  (physical hν hv ht).subtypeₗᵢ

def placement : physical hν hv ht →ₗᵢ[ℂ] Ultra.Space V Wave.Layer :=
  into (H := ↥(physical hν hv ht)) (clock hν t) V (inclusion hν hv ht)

theorem placement_vacuum :
    placement hν hv ht (vacuumPhysical hν hv ht) = vector V Wave.state := rfl

/-- One compression to the vacuum sector, including for arbitrary exterior data. -/
def read (X : operators Wave.Layer) : physical hν hv ht →L[ℂ] physical hν hv ht :=
  pullback (H := ↥(physical hν hv ht)) (inclusion hν hv ht) ((clock hν t).compress V X)

theorem pullback_read (X : operators Wave.Layer) :
    pullback (H := ↥(physical hν hv ht)) (placement hν hv ht) (operator V X) = read hν hv ht X :=
  by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [read,pullback_inner,pullback_inner,Flow.compress_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rfl

theorem read_inner (X : operators Wave.Layer) (x y : physical hν hv ht) :
    ⟪x,read hν hv ht X y⟫_ℂ =
      ⟪placement hν hv ht x,operator V X (placement hν hv ht y)⟫_ℂ := by
  rw [← pullback_read,pullback_inner]

variable {P : Patch} {X : operators Wave.Layer}

theorem read_apply (hP : Framed V t P) (hX : Wave.On V P X) (x : physical hν hv ht) :
    (clock hν t).compress V X (inclusion hν hv ht x) =
      inclusion hν hv ht (read hν hv ht X x) :=
  pullback_subtype (compress_physical hν hv ht hP hX x.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
