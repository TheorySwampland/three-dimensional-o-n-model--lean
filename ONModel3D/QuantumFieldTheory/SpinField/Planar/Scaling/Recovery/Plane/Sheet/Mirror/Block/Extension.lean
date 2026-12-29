module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Norm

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

/-- The pairing on finite cylinders determines the transformation on
all bounded future readings, by the reflected norm estimate. -/
theorem push_project (hν : IsFreeBoundaryState betaChi ν) (hT : Realizes x y T)
    (V : Reading) : T (compress ν V) = compress ν (push B V) := by
  let seeds : Set (Whole ν) := {v | ∃ (r : Finset Bit) (a : Row r), atom ν a = v}
  let K : Submodule ℂ Reading :=
    LinearMap.ker (T.toLinearMap.comp (compress ν) - (compress ν).comp (push B))
  have hs : Submodule.span ℂ seeds ≤ K.map (compress ν) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,a,rfl⟩
    refine ⟨seed a,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_),compress_seed ν a⟩
    change T (compress ν (seed a)) = compress ν (push B (seed a))
    rw [compress_seed,push_atom B hν hT]
  have hd : compress ν V ∈ closure (Submodule.span ℂ seeds : Set (Whole ν)) := by
    change compress ν V ∈ (Submodule.span ℂ seeds).topologicalClosure
    rw [show (Submodule.span ℂ seeds).topologicalClosure = ⊤ from atom_dense ν]
    exact Submodule.mem_top
  let E := {z : Whole ν | ‖T z - compress ν (push B V)‖ ≤ ‖z - compress ν V‖}
  have he : IsClosed E := isClosed_le
    ((T.continuous.sub continuous_const).norm) ((continuous_id.sub continuous_const).norm)
  have hsub : (Submodule.span ℂ seeds : Set (Whole ν)) ⊆ E := by
    intro z hz
    obtain ⟨W,hW,rfl⟩ := hs hz
    have hw : T (compress ν W) = compress ν (push B W) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hW)
    change ‖T (compress ν W) - compress ν (push B V)‖ ≤ ‖compress ν W - compress ν V‖
    rw [hw,← map_sub,← map_sub,← map_sub]
    exact norm_push B hν (W - V)
  have h := closure_minimal hsub he hd
  change ‖T (compress ν V) - compress ν (push B V)‖ ≤ ‖compress ν V - compress ν V‖ at h
  rw [sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (h.antisymm (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
