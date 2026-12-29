module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate

/-! # The Hilbert space and observables of the physical vacuum sector -/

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

/-- A named Hilbert type for the closed vacuum sector. Its operator
algebra uses the Hilbert structure inherited from the regular space. -/
def Hilbert := ↥(physical hν hv ht)

instance : NormedAddCommGroup (Hilbert hν hv ht) :=
  inferInstanceAs (NormedAddCommGroup (physical hν hv ht))

instance : InnerProductSpace ℂ (Hilbert hν hv ht) :=
  inferInstanceAs (InnerProductSpace ℂ (physical hν hv ht))

instance : CompleteSpace (Hilbert hν hv ht) :=
  inferInstanceAs (CompleteSpace (physical hν hv ht))

def identify : Hilbert hν hv ht ≃ₗᵢ[ℂ] physical hν hv ht :=
  LinearIsometryEquiv.refl ℂ ↥(physical hν hv ht)

def inject : Hilbert hν hv ht →ₗᵢ[ℂ] (clock hν t).regular V :=
  (inclusion hν hv ht).comp (identify hν hv ht).toLinearIsometry

theorem inject_mem (x : Hilbert hν hv ht) :
    inject hν hv ht x ∈ physical hν hv ht :=
  (identify hν hv ht x).property

theorem inject_onto {x : (clock hν t).regular V} (hx : x ∈ physical hν hv ht) :
    ∃ y, inject hν hv ht y = x := ⟨(identify hν hv ht).symm ⟨x,hx⟩,rfl⟩

def origin : Hilbert hν hv ht := (identify hν hv ht).symm (vacuumPhysical hν hv ht)

theorem origin_norm : ‖origin hν hv ht‖ = 1 :=
  ((identify hν hv ht).symm.norm_map _).trans (norm_vacuumPhysical hν hv ht)

theorem inject_origin :
    inject hν hv ht (origin hν hv ht) = ground hν hv ht := rfl

def realize : Hilbert hν hv ht →ₗᵢ[ℂ] Ultra.Space V Wave.Layer :=
  into (clock hν t) V (inject hν hv ht)

theorem realize_origin :
    realize hν hv ht (origin hν hv ht) = vector V Wave.state := rfl

def observe (X : operators Wave.Layer) : Hilbert hν hv ht →L[ℂ] Hilbert hν hv ht :=
  pullback (inject hν hv ht) ((clock hν t).compress V X)

theorem realize_observe (X : operators Wave.Layer) :
    pullback (realize hν hv ht) (operator V X) = observe hν hv ht X :=
  pullback_compress _ _ _ _

theorem star_observe (X : operators Wave.Layer) :
    star (observe hν hv ht X) = observe hν hv ht (dagger X) := by
  rw [observe,observe,← pullback_star,Flow.compress_adjoint _ _ X (dagger X)
    (.of_forall fun _ => rfl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
