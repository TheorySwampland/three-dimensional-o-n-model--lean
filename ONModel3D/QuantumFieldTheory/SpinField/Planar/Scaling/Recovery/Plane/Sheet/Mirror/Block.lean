module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Light.Plane (atom atom_dense atom_refine)
open Light.Wave (restrictBits)
open scoped Classical

variable {x y : Row s} (B : Gate x y) {T : Whole ν →L[ℂ] Whole ν}

theorem test_reading (hν : IsFreeBoundaryState betaChi ν) (U : Config → ℂ)
    (hU : Measurable[observed 2 (lower 0 0)] U) (bU : Bounded U) (V : Reading) :
    (∫ σ, star (U σ) * V.val σ ∂ν.toMeasure) =
      ⟪project (readLp ν U hU bU),compress ν V⟫ := by
  let u := readLp ν U hU bU
  let v := readLp ν V.val (measurable_read V) (bound_read V)
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨U,hU.stronglyMeasurable,readLp_ae ν U hU bU⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨V.val,(measurable_read V).stronglyMeasurable,vector_ae ν V⟩
  rw [← Time.readLp_inner ν U V.val hU (measurable_read V) bU (bound_read V)]
  change ⟪u,v⟫ = ⟪project u,project v⟫
  rw [Time.cross_inner hν hu hv]
  unfold project
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- Realize a matrix unit by a two-layer spin reading. A test strictly
above the action is unchanged by the layer-zero rotations. -/
theorem inserts (hν : IsFreeBoundaryState betaChi ν) (hT : Realizes x y T) :
    Time.Inserts hν (value B) T := by
  intro U V hU hV bU bV
  let W : Reading := ⟨V,Time.future_at_zero hV,bV⟩
  have hv (σ : Config) : V (B.change σ) = V σ := by
    apply dependsOn_of_observed hV
    intro i hi
    change 1 ≤ i 0 at hi
    exact B.change_off σ (by omega)
  change _ = ⟪project (readLp ν U hU bU),T (compress ν W)⟫
  rw [push_project B hν hT,← test_reading hν U hU bU]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change star (U σ) * value B σ * V σ = star (U σ) * (value B σ * V (B.change σ))
  rw [hv,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
