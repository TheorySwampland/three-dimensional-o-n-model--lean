module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Path

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

namespace Compressed

/-! A small finite displacement followed by a factor-two change of
scale on the exterior variables acts contractively on the entire
space of finite magnetic words. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {u v : Point 2}

variable {ι : Type} [Fintype ι]

private theorem decreases (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hu : radius u ≤ 1/8)
    (w : ι → Word) (c : ι → ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ a : ℝ, HasDerivAt (fun t => ‖combine w c (path G Δ u t)‖^2) a s ∧ a ≤ 0 := by
  let z := fun i => atWord (good hu hs (w i))
  let b := fun i => c i * weight Δ (w i) (width s) (s • u)
  have he : combine w c (path G Δ u s) = combine z b (vector G Δ) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold b z
    rw [mul_smul,vector_eq_state]
    rfl
  have hd : HasDerivAt (fun t => combine w c (path G Δ u t))
      ((width s)⁻¹ • combine z b (generator G Δ u)) s := by
    have hv : (∑ i, c i • (width s)⁻¹ • weight Δ (w i) (width s) (s • u) •
        generator G Δ u (z i)) = (width s)⁻¹ • combine z b (generator G Δ u) := by
      rw [combine,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold b
      rw [smul_comm (c i),mul_smul]
    rw [← hv]
    exact HasDerivAt.fun_sum fun i _ => (path_deriv hc hu hs (w i)).fun_const_smul (c i)
  have hf := hd.inner ℝ hd
  simp only [real_inner_self_eq_norm_sq,he,real_inner_smul_left,real_inner_smul_right] at hf
  refine ⟨_,hf,?_⟩
  rw [real_inner_comm (combine z b (vector G Δ))]
  have hm := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (width_pos hs).le)
    (generator_nonpos hc hb hu z b)
  exact add_nonpos hm hm

theorem moved_bound (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hu : radius u ≤ 1/8)
    (w : ι → Word) (c : ι → ℝ) :
    ‖combine w c (moved G Δ u)‖ ≤ ‖combine w c (vector G Δ)‖ := by
  have h := fun s (hs : s ∈ Set.Icc (0:ℝ) 1) => decreases hc hb hu w c hs
  have hm : AntitoneOn (fun t => ‖combine w c (path G Δ u t)‖^2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨a,ha,hb'⟩ := h t (interior_subset ht)
    exact ha.deriv.trans_le hb'
  have he := hm (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only at he
  rw [path_one,path_zero] at he
  exact le_of_sq_le_sq he (norm_nonneg _)

end Compressed

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
