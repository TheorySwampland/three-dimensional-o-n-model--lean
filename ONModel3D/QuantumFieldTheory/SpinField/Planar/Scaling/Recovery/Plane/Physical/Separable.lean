module

public import UniqueCFT.Entropy.WordTransport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A cyclic first tensor factor makes the second space separable. A sequence of finite tensors supporting the vacuum suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical


open Filter UniformSpace TopologicalSpace
open Scaling.Equator.Loop.Time.Lower.Splitting
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped TensorProduct Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem slice_pair (u x y : H) :
    (second u).adjoint (pair x y) = inner ℂ u x • y := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right,second_apply,inner_pair,inner_smul_right]

private theorem finite_slice (u : H) (z : H ⊗[ℂ] H) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
      ∀ A : H →L[ℂ] H, (second u).adjoint (rep A 1 (z : Product H)) ∈ V := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨Submodule.span ℂ {y},inferInstance,fun A => ?_⟩
    change (second u).adjoint (rep A 1 (pair x y)) ∈ _
    rw [rep_pair,slice_pair,one_apply_eq_self]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  | add x y hx hy =>
    obtain ⟨V,hV,hx⟩ := hx
    obtain ⟨W,hW,hy⟩ := hy
    refine ⟨V ⊔ W,inferInstance,fun A => ?_⟩
    rw [Completion.coe_add,map_add,map_add]
    exact Submodule.add_mem_sup (hx A) (hy A)

theorem separable_of_split {A : VonNeumannAlgebra H} {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hc : Cyclic A Ω) (e : H ≃ₗᵢ[ℂ] Product H)
    (he : ∀ X ∈ A, e (X Ω) = rep X 1 (e Ω)) :
    SeparableSpace H := by
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe (e Ω))
  choose z hz using hv
  have ht : Tendsto (fun n => (z n : Product H)) atTop (𝓝 (e Ω)) := by
    simpa only [hz] using hlim
  choose V hf hV using fun n => finite_slice Ω (z n)
  have hs (n : ℕ) : IsSeparable (V n : Set H) := by
    let : FiniteDimensional ℂ (V n) := hf n
    let : ProperSpace (V n) := FiniteDimensional.proper ℂ (V n)
    exact IsSeparable.of_subtype _
  let S := ⋃ n, (V n : Set H)
  have hd : Dense S := by
    have hclosed : IsClosed {x : H | (second Ω).adjoint (e x) ∈ closure S} :=
      isClosed_closure.preimage ((second Ω).adjoint.continuous.comp e.continuous)
    have h (x : H) : (second Ω).adjoint (e x) ∈ closure S := by
      refine closure_minimal ?_ hclosed (hc x)
      rintro _ ⟨X,rfl⟩
      change (second Ω).adjoint (e (X.val Ω)) ∈ closure S
      rw [he X.val X.property]
      have hc' := (second Ω).adjoint.continuous.comp (rep X.val 1).continuous
      apply isClosed_closure.mem_of_tendsto ((hc'.tendsto _).comp ht)
      exact .of_forall fun n => subset_closure (Set.mem_iUnion.mpr ⟨n,hV n X.val⟩)
    intro y
    have hy := h (e.symm (pair Ω y))
    rwa [e.apply_symm_apply,slice_pair,inner_self_eq_norm_sq_to_K,hΩ,
      RCLike.ofReal_one,one_pow,one_smul] at hy
  exact hd.isSeparable_iff.mp (IsSeparable.iUnion hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical
end
