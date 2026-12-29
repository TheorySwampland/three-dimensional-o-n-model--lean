module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On apertures at most one the high finite difference of axial
insertions keeps the cubic price of the original estimate, for every
nonnegative energy up to three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Stress
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open QFTInfra.Foundation (Point radius)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2} {R t : Spacing} {δ : ℝ} {n : ℕ}

theorem low_price (h₁ : d ≤ 3) (hR : R.val ≤ 1) :
    (R.val^d)⁻¹ ≤ (R.val^3)⁻¹ := by
  refine inv_anti₀ (pow_pos R.property 3) ?_
  rw [← Real.rpow_ofNat]
  exact Real.rpow_le_rpow_of_exponent_ge R.property hR h₁

theorem axial_difference (hR₁ : R.val ≤ 1) (hd₀ : 0 ≤ d) (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (he : radius e = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/16) (hn : 0 < n)
    (ht : t.val ≤ δ*R.val) (B : Radial.exterior s x R) :
    |∑ j : Fin (n+1), differenceWeight n j.val *
      ⟪emission s h d z ((rowHeight R t δ hδ j).val • e + x) (halfHeight (rowHeight R t δ hδ j)),
        B.val⟫| ≤ 8*((R.val^3)⁻¹*‖z‖)*(8*δ)^n*‖B.val‖ := by
  let T (j : Fin (n+1)) := rowHeight R t δ hδ j
  let v (j : Fin (n+1)) := (T j).val/R.val
  let V (j : Fin (n+1)) := axialState s h d z x e R (T j) he (rowHeight_small hδ hδ' hn ht j)
  let c (j : Fin (n+1)) := differenceWeight n j.val
  let M := (R.val^d)⁻¹*‖z‖
  have hv (j : Fin (n+1)) : 0 ≤ v j ∧ v j ≤ 2*δ := by
    refine ⟨div_nonneg (T j).property.le R.property.le,?_⟩
    change (rowHeight R t δ hδ j).val/R.val ≤ _
    rw [rowHeight_div hδ hn]
    have hj : (j.val:ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    have hh := mul_le_mul_of_nonneg_right hj (show 0 ≤ δ/(n:ℝ) by positivity)
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hh
    linarith only [hh,(div_le_iff₀ R.property).mpr ht]
  have hc : (∑ j, |c j|) ≤ (2:ℝ)^n := by
    rw [Fin.sum_univ_eq_sum_range (fun j => |differenceWeight n j|)]
    exact (difference_mass n).le
  have hm (k : ℕ) (hk : k < n) : ∑ j, c j * v j^k = 0 := by
    simp only [c,v,T,rowHeight_div hδ hn]
    rw [Fin.sum_univ_eq_sum_range (fun j => differenceWeight n j * (t.val/R.val+(j:ℝ)*(δ/(n:ℝ)))^k)]
    exact difference_moment _ _ hk
  have hGram (i j : Fin (n+1)) : ⟪V i,V j⟫ = M^2 * ((1-v i*v j)^(2*d))⁻¹ := by
    rw [show ⟪V i,V j⟫ = _ from axial_kernel s h ho hd hz hl he (rowHeight_small hδ hδ' hn ht i)
      (rowHeight_small hδ hδ' hn ht j)]
    have hs : (R.val^(2*d))⁻¹ = ((R.val^d)⁻¹)^2 := by
      rw [two_mul,Real.rpow_add R.property,mul_inv,sq]
    simp only [v,M,T,div_mul_div_comm,mul_pow,hs,pow_two R.val]
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg R.property.le _)) (norm_nonneg _)
  have hnV : ‖∑ j, c j • V j‖ ≤ 8*M*(8*δ)^n :=
    power_difference (by linarith only [hd₀]) (by linarith only [hd]) Finset.univ V c v n hM hδ hδ'
      (fun i _ => hv i) hc hm (fun i _ j _ => hGram i j)
  have hpair (j : Fin (n+1)) :
      ⟪emission s h d z ((T j).val • e+x) (halfHeight (T j)),B.val⟫ =
        ⟪V j,Radial.outward s x R B⟫ :=
    Radial.pairing s x R (axial s h d z x e R (T j) he
      (rowHeight_small hδ hδ' hn ht j)) B
  change |∑ j, c j * ⟪emission s h d z ((T j).val • e + x) (halfHeight (T j)),B.val⟫| ≤ _
  simp_rw [hpair,← real_inner_smul_left,← sum_inner]
  refine ((abs_real_inner_le_norm ..).trans
    (mul_le_mul hnV (Radial.outward_norm ..) (norm_nonneg _) (by positivity))).trans ?_
  have hp : M ≤ (R.val^3)⁻¹*‖z‖ :=
    mul_le_mul_of_nonneg_right (low_price hd hR₁) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
