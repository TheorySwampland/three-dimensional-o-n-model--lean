module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! Two real magnetic copies use the Hilbert tensor norm. The two
factors of a bounded operation need not be equal. In particular only
one of them will incur each singular short edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter UniformSpace
open scoped Topology InnerProductSpace TensorProduct

namespace Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Space (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  Completion (H ⊗[ℝ] H)

def simple (x y : H) : Space H := ↑(x ⊗ₜ[ℝ] y)

theorem simple_norm (x y : H) : ‖simple x y‖ = ‖x‖ * ‖y‖ := by
  rw [simple,Completion.norm_coe,TensorProduct.norm_tmul]

theorem simple_inner (x y z w : H) :
    ⟪simple x y,simple z w⟫_ℝ = ⟪x,z⟫_ℝ * ⟪y,w⟫_ℝ := by
  rw [simple,simple,Completion.inner_coe,TensorProduct.inner_tmul]

theorem simple_limit {X : Type*} {l : Filter X} {f g : X → H} {x y : H}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => simple (f i) (g i)) l (𝓝 (simple x y)) := by
  have ht : Continuous (fun u : H × H => simple u.1 u.2) :=
    (Completion.continuous_coe _).comp TensorProduct.continuous_tmul
  exact (ht.tendsto (x,y)).comp (hf.prodMk_nhds hg)

def both (A B : H →L[ℝ] H) : Space H →L[ℝ] Space H :=
  (TensorProduct.mapL A B).completion

theorem both_simple (A B : H →L[ℝ] H) (x y : H) :
    both A B (simple x y) = simple (A x) (B y) := by
  rw [both,simple,ContinuousLinearMap.completion_apply_coe,TensorProduct.mapL_tmul]
  rfl

theorem both_bound (A B : H →L[ℝ] H) :
    ‖both A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (both A B).opNorm_le_bound (mul_nonneg A.opNorm_nonneg B.opNorm_nonneg) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le ((both A B).continuous.norm) (continuous_const.mul continuous_norm)
  | ih x =>
    rw [both,ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
    exact (TensorProduct.mapL A B).le_of_opNorm_le (TensorProduct.norm_mapL_le A B) x

def atoms (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Set (Space H) :=
  {u | ∃ x y, simple x y = u}

theorem total (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (Submodule.span ℝ (atoms H)).topologicalClosure = ⊤ := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  refine Completion.denseRange_coe.mono ?_
  rintro _ ⟨u,rfl⟩
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    exact Submodule.subset_span (show simple x y ∈ atoms H from ⟨x,y,rfl⟩)
  | add a b ha hb =>
    rw [Completion.coe_add]
    exact Submodule.add_mem _ ha hb

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
