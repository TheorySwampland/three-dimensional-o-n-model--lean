module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating

/-! The closed span of alternating products from a subspace is stable
under simultaneous and symmetrized actions preserving that subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter UniformSpace
open scoped Topology InnerProductSpace TensorProduct

namespace Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def skew (N : Submodule ℝ H) : Submodule ℝ (Space H) :=
  (Submodule.span ℝ {v : Space H | ∃ x ∈ N, ∃ y ∈ N, wedge x y = v}).topologicalClosure

variable {N : Submodule ℝ H} {x y : H} {v : Space H}

theorem skew_mem (hx : x ∈ N) (hy : y ∈ N) : wedge x y ∈ skew N :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)

private theorem preserve (T : Space H →L[ℝ] Space H)
    (h : ∀ x ∈ N, ∀ y ∈ N, T (wedge x y) ∈ skew N)
    (hv : v ∈ skew N) : T v ∈ skew N := by
  have hp : skew N ≤ (skew N).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact h x hx y hy
  exact hp hv

theorem both_mem {A : H →L[ℝ] H} (ha : ∀ x ∈ N, A x ∈ N) (hv : v ∈ skew N) :
    both A A v ∈ skew N := by
  refine preserve _ (fun x hx y hy => ?_) hv
  rw [both_wedge]
  exact skew_mem (ha x hx) (ha y hy)

theorem mixed_mem {A B : H →L[ℝ] H} (ha : ∀ x ∈ N, A x ∈ N) (hb : ∀ x ∈ N, B x ∈ N)
    (hv : v ∈ skew N) : mixed A B v ∈ skew N := by
  refine preserve _ (fun x hx y hy => ?_) hv
  rw [mixed_wedge]
  exact (skew N).smul_mem _ ((skew N).add_mem (skew_mem (ha x hx) (hb y hy))
    (skew_mem (hb x hx) (ha y hy)))

def bundle (x : H) : H →L[ℝ] Space H where
  toFun := wedge x
  map_add' y z := by
    simp only [wedge,simple,TensorProduct.tmul_add,TensorProduct.add_tmul,Completion.coe_add]
    module
  map_smul' r y := by
    simp only [wedge,simple,TensorProduct.tmul_smul,← TensorProduct.smul_tmul',
      Completion.coe_smul,RingHom.id_apply]
    module
  cont := continuous_iff_continuousAt.mpr fun y =>
    wedge_limit (tendsto_const_nhds (x := x)) tendsto_id

theorem bundle_apply (x y : H) : bundle x y = wedge x y := rfl

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
