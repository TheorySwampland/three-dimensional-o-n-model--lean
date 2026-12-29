module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Compression

/-! A magnetic cosine determines one linear action on the closed
real span of the words. Extend it by zero on the orthogonal
complement so that its bounds do not depend on the choice of weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

abbrev region (K : Kernel 2) (Δ : ℝ) :=
  (Submodule.span ℝ (Set.range fun a : Sheet => a.value K Δ)).topologicalClosure

theorem value_mem (a : Sheet) (K : Kernel 2) (Δ : ℝ) :
    a.value K Δ ∈ region K Δ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))

structure Action (K : Kernel 2) (Δ : ℝ) (P : Slice s) where
  map : Magnetic K Δ →L[ℝ] Magnetic K Δ
  acts : Acts P map
  restrict : ∀ x, map ((region K Δ).starProjection x) = map x

namespace Action

variable {P : Slice s} {T : Magnetic K Δ →L[ℝ] Magnetic K Δ}

def ofMap (h : Acts P T) : Action K Δ P where
  map := T.comp (region K Δ).starProjection
  acts a := by
    rw [ContinuousLinearMap.comp_apply,Submodule.starProjection_eq_self_iff.mpr (value_mem a K Δ)]
    exact h a
  restrict x := by
    rw [ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem (region K Δ) x)]
    rfl

theorem eq_on (A : Action K Δ P) (h : Acts P T) (x : Magnetic K Δ) :
    A.map x = T ((region K Δ).starProjection x) := by
  rw [← A.restrict]
  refine ContinuousLinearMap.eqOn_closure_span (f := A.map) (g := T)
    (s := Set.range fun a : Sheet => a.value K Δ) ?_ (Submodule.starProjection_apply_mem (region K Δ) x)
  rintro _ ⟨a,rfl⟩
  exact (A.acts a).trans (h a).symm

theorem norm_le (A : Action K Δ P) (h : Acts P T) : ‖A.map‖ ≤ ‖T‖ := by
  refine A.map.opNorm_le_bound T.opNorm_nonneg fun x => ?_
  rw [A.eq_on h]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((region K Δ).norm_starProjection_apply_le x) T.opNorm_nonneg)

theorem inside (A : Action K Δ P) (x : Magnetic K Δ) :
    A.map x ∈ region K Δ := by
  rw [← Submodule.starProjection_eq_self_iff]
  change ((region K Δ).starProjection.comp A.map) x = _
  have h : Acts P ((region K Δ).starProjection.comp A.map) := by
    intro a
    rw [ContinuousLinearMap.comp_apply,A.acts,map_smul,map_add,
      Submodule.starProjection_eq_self_iff.mpr (value_mem _ _ _),
      Submodule.starProjection_eq_self_iff.mpr (value_mem _ _ _)]
  simpa only [ContinuousLinearMap.comp_apply,A.restrict] using (A.eq_on h x).symm

end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
