module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Transfer

/-! Compute the complementary projection and its rank without identifying any eigenvectors between different laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Rank

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


variable {U V : Submodule ℝ (Hall K Δ)}
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ (V ⊓ Uᗮ : Submodule ℝ (Hall K Δ))]

theorem difference (h : U ≤ V) :
    (V ⊓ Uᗮ).starProjection = V.starProjection - U.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  rw [_root_.sub_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨V.sub_mem (V.starProjection_apply_mem x) (h (U.starProjection_apply_mem x)),?_⟩ ?_
  · refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
    rw [inner_sub_right,← V.inner_starProjection_left_eq_right,
      ← U.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (h hy),
      Submodule.starProjection_eq_self_iff.mpr hy,sub_self]
  intro y hy
  rw [inner_sub_left,inner_sub_left,V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hy.1,
    (Submodule.mem_orthogonal _ _).mp hy.2 _ (U.starProjection_apply_mem x),
    sub_zero,sub_self]

omit [FiniteDimensional ℝ V] in
theorem add_size (h : U ≤ V) : size V = size U + size (V ⊓ Uᗮ) := by
  have hs : U ⊔ (V ⊓ Uᗮ) = V := by
    refine le_antisymm (sup_le h inf_le_left) (fun x hx => ?_)
    exact Submodule.mem_sup.mpr ⟨_,U.starProjection_apply_mem x,_,
      ⟨V.sub_mem hx (h (U.starProjection_apply_mem x)),U.sub_starProjection_mem_orthogonal x⟩,
      add_sub_cancel ..⟩
  have hd : U ⊓ (V ⊓ Uᗮ) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx.2.2 x hx.1)
  unfold size
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,hs,hd,finrank_bot,add_zero]

theorem Limit.difference {A B : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}
    (ha : Limit l U A) (hb : Limit l V B) (h : U ≤ V) :
    Limit l (V ⊓ Uᗮ) (fun i => B i - A i) := by
  intro x
  rw [Rank.difference h]
  exact (hb x).sub (ha x)

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
