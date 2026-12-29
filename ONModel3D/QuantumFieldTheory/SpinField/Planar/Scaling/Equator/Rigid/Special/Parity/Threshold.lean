module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Energy

/-! Two quarter-turn tests determine every component of a traceless
symmetric tensor. Full rotations identify the same family across the
diagonal and shear components. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open QFTInfra.CFT Stress Stress.Insertion.Radial Real
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial.Mirror (Quarter)
open Thermal.Infrared.Energy (spatial_flow)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ 3))
    (v : Family (Space G Δ))
    (hs : ∀ i j, v i j = v j i) (ht : ∑ i, v i i = 0)
    (hr : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
      spatial G Δ B (v i j) = rotate B v i j)
    (hm : ∀ i j, v i j ∈ Band G Δ 3) (hl : ∀ i j, Lowest (v i j))

include hc hb hf hs hr hm hl

private theorem axes :
    Eigen G Δ 3 (v 0 1) ∧ Eigen G Δ 3 (v 0 0 - v 1 1) := by
  have hQ := plane_orthogonal (by decide : (0:Fin 3) ≠ 1) (-(π/2))
  have h₁ : Quarter (v 0 1) := by
    rw [Quarter,turn,hr _ hQ]
    norm_num [rotate,Fin.sum_univ_three,planeFrame,Matrix.single_apply,Matrix.one_apply,hs 1 0]
  have h₂ : Quarter (v 0 0 - v 1 1) := by
    rw [Quarter,turn,map_sub,hr _ hQ,hr _ hQ]
    norm_num [rotate,Fin.sum_univ_three,planeFrame,Matrix.single_apply,Matrix.one_apply,neg_sub]
  refine ⟨h₁.endpoint hc hb (hl _ _) hf (hm _ _),
    h₂.endpoint hc hb ?_ hf ((Band G Δ 3).sub_mem (hm _ _) (hm _ _))⟩
  intro i a
  rw [inner_sub_left,hl _ _ i a,hl _ _ i a,sub_zero]

private theorem distinct {i j : Fin 3} (h : i ≠ j) :
    Eigen G Δ 3 (v i j) ∧ Eigen G Δ 3 (v i i - v j j) := by
  obtain ⟨e,h₀,h₁⟩ := place_pair h
  obtain ⟨B,hB,hw⟩ := permute (G := G) (Δ := Δ) e
  have ha {x : Space G Δ} (hx : Eigen G Δ 3 x) : Eigen G Δ 3 (spatial G Δ B x) := by
    intro t ht
    rw [spatial_flow hc hb hB ht,hx t ht,map_smul]
  obtain ⟨hx,hy⟩ := axes hc hb hf v hs hr hm hl
  simpa only [map_sub,hr B hB,hw,h₀,h₁] using And.intro (ha hx) (ha hy)

include ht in
theorem threshold (i j : Fin 3) : v i j ∈ Primary G Δ 3 := by
  refine ⟨?_,hl i j⟩
  by_cases h : i = j
  · subst j
    have he (j : Fin 3) : Eigen G Δ 3 (v i i - v j j) := by
      by_cases h : i = j
      · subst j
        intro t _
        rw [sub_self,map_zero,smul_zero]
      exact (distinct hc hb hf v hs hr hm hl h).2
    have ha : ∑ j, (v i i - v j j) = (3:ℝ) • v i i := by
      rw [Finset.sum_sub_distrib,ht,sub_zero,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    intro t hu
    apply smul_right_injective (Space G Δ) (by norm_num : (3:ℝ) ≠ 0)
    change (3:ℝ) • flow G Δ t (v i i) = (3:ℝ) • (t^(3:ℝ) • v i i)
    rw [← map_smul,smul_comm (3:ℝ) (t^(3:ℝ)),← ha,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => he k t hu
  exact (distinct hc hb hf v hs hr hm hl h).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
