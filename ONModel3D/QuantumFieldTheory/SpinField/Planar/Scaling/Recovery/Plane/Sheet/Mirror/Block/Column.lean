module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense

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

theorem atom_entry (hν : IsFreeBoundaryState betaChi ν)
    (hT : Realizes x y T) {u : Finset Bit} (a : Row t) (b : Row u) :
    ⟪atom ν a,T (atom ν b)⟫ = ⟪atom ν a,compress ν (push B (seed b))⟫ := by
  let r := (t ∪ u) \ s
  have hs : Disjoint s r := disjoint_sdiff_self_right
  have hu : t ∪ u ⊆ s ∪ r := by
    intro i hi
    by_cases h : i ∈ s
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have ha : t ⊆ s ∪ r := Finset.subset_union_left.trans hu
  have hb : u ⊆ s ∪ r := Finset.subset_union_right.trans hu
  rw [atom_refine ν ha a,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : restrictBits ha c = a
  · rw [ite_eq_left hc,atom_refine ν hb b,seed_refine hb b,map_sum,map_sum,map_sum,
      inner_sum,inner_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : restrictBits hb d = b
    · rw [ite_eq_left hd,ite_eq_left hd]
      exact seed_entry B hν hT hs c d
    rw [ite_eq_right hd,ite_eq_right hd,map_zero,map_zero,map_zero]
  rw [ite_eq_right hc,inner_zero_left,inner_zero_left]

theorem push_atom (hν : IsFreeBoundaryState betaChi ν) (hT : Realizes x y T) (b : Row t) :
    T (atom ν b) = compress ν (push B (seed b)) := by
  let d := T (atom ν b) - compress ν (push B (seed b))
  let K := ℂ ∙ d
  let seeds : Set (Whole ν) := {v | ∃ (r : Finset Bit) (a : Row r), atom ν a = v}
  have hs : Submodule.span ℂ seeds ≤ Kᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨r,a,rfl⟩
    change atom ν a ∈ (ℂ ∙ d)ᗮ
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    unfold d
    rw [inner_sub_right,atom_entry B hν hT a b,sub_self])
  have ht := Submodule.topologicalClosure_minimal _ hs (Submodule.isClosed_orthogonal K)
  rw [show (Submodule.span ℂ seeds).topologicalClosure = ⊤ from atom_dense ν] at ht
  have hz : d ∈ Kᗮ := ht Submodule.mem_top
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
