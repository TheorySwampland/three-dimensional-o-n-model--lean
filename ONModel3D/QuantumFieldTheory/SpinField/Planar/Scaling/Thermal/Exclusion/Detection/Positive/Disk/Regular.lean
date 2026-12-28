module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Column

/-! Approximate finite sums of unnormalized orthogonal cells by
their regularized compression. No lower bound on an individual
cell probability is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open InnerProductSpace (rankOne)

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J] {δ : ℝ} (v : J → E) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = 0) (hd : 0 < δ)

theorem regularized (i : J) :
    dist ((Partition.regularize v ho hd).compress (v i)) (v i) ≤ Real.sqrt δ := by
  let P := Partition.regularize v ho hd
  have he : P.compress (v i) = (‖v i‖^2 / (‖v i‖^2 + δ)) • v i := by
    rw [P.action,Finset.sum_eq_single i]
    · let a := (Real.sqrt (‖v i‖^2 + δ))⁻¹
      change ⟪a • v i,v i⟫_ℝ • (a • v i) = _
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,smul_smul,mul_right_comm,← sq]
      unfold a
      rw [inv_pow,Real.sq_sqrt (by positivity),div_eq_inv_mul]
    · intro j _ hj
      simp only [P,Partition.regularize,real_inner_smul_left,ho j i hj,mul_zero,zero_smul]
    simp
  change dist (P.compress (v i)) (v i) ≤ _
  rw [dist_comm,he,dist_eq_norm]
  have hr : v i - (‖v i‖^2 / (‖v i‖^2 + δ)) • v i =
      (δ / (‖v i‖^2 + δ)) • v i := by
    rw [sub_eq_iff_eq_add,← add_smul,← add_div,add_comm δ,div_self (by positivity),one_smul]
  rw [hr,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have ht : Real.sqrt δ * ‖v i‖ ≤ ‖v i‖^2 + δ := by
    nlinarith only [Real.sq_sqrt hd.le,sq_nonneg (Real.sqrt δ - ‖v i‖),sq_nonneg ‖v i‖,hd]
  exact (by rw [← mul_assoc,← sq,Real.sq_sqrt hd.le] :
    Real.sqrt δ * (Real.sqrt δ * ‖v i‖) = δ * ‖v i‖).symm.trans_le
      (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))

theorem regularized_sum (g : J → ℝ) {C : ℝ} (hg : ∀ j, ‖g j‖ ≤ C) :
    dist ((Partition.regularize v ho hd).compress (∑ j, g j • v j)) (∑ j, g j • v j) ≤
      Fintype.card J * C * Real.sqrt δ := by
  rw [dist_eq_norm,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have ht : (∑ _j : J, C * Real.sqrt δ) = Fintype.card J * C * Real.sqrt δ := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  rw [← ht]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul,← smul_sub,norm_smul,← dist_eq_norm]
  exact mul_le_mul (hg i) (regularized v ho hd i) dist_nonneg ((norm_nonneg _).trans (hg i))

theorem residual (w : E) (g : J → ℝ) {C : ℝ} (hg : ∀ j, ‖g j‖ ≤ C) :
    dist ((Partition.regularize v ho hd).compress w) w ≤
      2 * dist w (∑ j, g j • v j) + Fintype.card J * C * Real.sqrt δ := by
  let P := Partition.regularize v ho hd
  let u := ∑ j, g j • v j
  have hp : dist (P.compress w) (P.compress u) ≤ dist w u := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact P.short _
  have he : dist (P.compress u) u ≤ Fintype.card J * C * Real.sqrt δ :=
    regularized_sum v ho hd g hg
  change dist (P.compress w) w ≤ 2 * dist w u + _
  linarith only [dist_triangle (P.compress w) (P.compress u) w,
    dist_triangle (P.compress u) u w,hp,he,dist_comm w u]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
