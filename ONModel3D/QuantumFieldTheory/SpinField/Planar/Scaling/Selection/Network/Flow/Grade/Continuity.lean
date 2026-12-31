module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Stencil

/-! Continuity on the finitely many support labels is sufficient for the moving inverse matrix and its scalar projection coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb

open Cut
open Filter
open scoped RealInnerProductSpace Ring Topology

variable {κ ι τ : Type} [Fintype κ] [Fintype ι] [Fintype τ]
    {a : ι → Label} {b : τ → Label} {c d : κ → Combination}
    {u : κ → ι → ℝ} {v : κ → τ → ℝ}

variable {I : Type*} {l : Filter I} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {x : ∀ i, Label → H i} {x₀ : Label → E}
    {U : I → κ → ι → ℝ} {V : I → κ → τ → ℝ}
    (hx : ∀ s t, Tendsto (fun i => ⟪x i s,x i t⟫) l (𝓝 ⟪x₀ s,x₀ t⟫))
    (hu : ∀ j k, Tendsto (fun i => U i j k) l (𝓝 (u j k)))
    (hv : ∀ j k, Tendsto (fun i => V i j k) l (𝓝 (v j k)))

include hx hu hv

theorem gram_limit (a : ι → Label) (b : τ → Label) :
    Tendsto (fun i => gram (evaluate (x i)) (list a (U i)) (list b (V i))) l
      (𝓝 (gram (evaluate x₀) (list a u) (list b v))) := by
  apply Cut.tendsto_matrix
  intro j k
  simp only [gram,pair_entry,Function.comp_apply,list_apply,sum_inner,real_inner_smul_left,
    inner_sum,real_inner_smul_right]
  exact tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ =>
    (hu k m).mul ((hv j n).mul (hx (b n) (a m)))

theorem coefficient_limit
    (hg : IsUnit (gram (evaluate x₀) (list a u) (list b v))) (j : Index κ ι τ) :
    Tendsto (fun i => coefficient (U i) (V i)
      (gram (evaluate (x i)) (list a (U i)) (list b (V i)))⁻¹ʳ j) l
        (𝓝 (coefficient u v (gram (evaluate x₀) (list a u) (list b v))⁻¹ʳ j)) := by
  obtain ⟨z,hz⟩ := hg
  have hc : ContinuousAt Ring.inverse (gram (evaluate x₀) (list a u) (list b v)) :=
    hz ▸ NormedRing.inverse_continuousAt z
  have ht := hc.tendsto.comp (gram_limit hx hu hv a b)
  exact ((((entry j.1 j.2.1).continuous.tendsto _).comp ht).mul
    (hv j.2.1 j.2.2.1)).mul (hu j.1 j.2.2.2)

theorem difference_limit
    (hg : IsUnit (gram (evaluate x₀) (list a u) (list b v))) (j : Index κ ι τ) :
    Tendsto (fun i => coefficient (U i) (V i)
      (gram (evaluate (x i)) (list a (U i)) (list b (V i)))⁻¹ʳ j -
        coefficient u v (gram (evaluate (x i)) (list a u) (list b v))⁻¹ʳ j) l (𝓝 0) := by
  have hu' : ∀ j k, Tendsto (fun _ : I => u j k) l (𝓝 (u j k)) := fun _ _ => tendsto_const_nhds
  have hv' : ∀ j k, Tendsto (fun _ : I => v j k) l (𝓝 (v j k)) := fun _ _ => tendsto_const_nhds
  have hh := (coefficient_limit hx hu hv hg j).sub
    (coefficient_limit (U := fun _ => u) (V := fun _ => v) hx hu' hv' hg j)
  rwa [sub_self] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb
end
