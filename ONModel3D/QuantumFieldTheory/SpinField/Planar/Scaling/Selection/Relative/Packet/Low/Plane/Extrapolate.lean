module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Extrapolate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite difference controls a low insertion at every smaller
height with the cubic price, provided the direct forecast error is
known at heights up to one. -/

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
    {z : space Q Δ} {x e : Point 2} {r t : Spacing} {δ κ C : ℝ}

private theorem difference_first {n : ℕ} (F : Fin (n+1) → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ j ≠ 0, |F j| ≤ A) :
    |F 0| ≤ |∑ j : Fin (n+1), differenceWeight n j.val * F j| + (2:ℝ)^n*A := by
  let c (j : Fin (n+1)) := differenceWeight n j.val
  have hc : ∑ j, |c j| = (2:ℝ)^n := by
    rw [Fin.sum_univ_eq_sum_range (fun j => |differenceWeight n j|)]
    exact difference_mass n
  let d := ∑ j : Fin n, c j.succ * F j.succ
  have he : (∑ j, c j * F j) - d = c 0 * F 0 := by rw [Fin.sum_univ_succ,add_sub_cancel_right]
  have hcost : |d| ≤ (2:ℝ)^n*A := by
    have ht : ∑ j : Fin n, |c j.succ| ≤ (2:ℝ)^n := by
      rw [Fin.sum_univ_succ] at hc
      linarith only [hc,abs_nonneg (c 0)]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simp only [abs_mul]
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hf j.succ (Fin.succ_ne_zero j)) (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ht hA
  have hi : |c 0 * F 0| = |F 0| := by
    rw [abs_mul,show |c 0| = 1 from difference_zero n,one_mul]
  rw [← hi,← he]
  exact (abs_sub ..).trans (add_le_add le_rfl hcost)

theorem extrapolate_low (hd₀ : 0 ≤ d) (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (he : radius e = 1) (hr : r.val ≤ 1) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hδκ : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ))
    (ht : t.val ≤ δ*(quarterAperture r).val) (hC : 0 ≤ C)
    (B : Radial.exterior s x (quarterAperture r))
    (hCauchy : ∀ u : Spacing, u.val ≤ 2*δ*(quarterAperture r).val →
      |⟪emission s h d z (u.val • e+x) (halfHeight u),B.val⟫| ≤
        C*(u.val^3)⁻¹*r.val^(2+2*κ)) :
    |⟪emission s h d z (t.val • e+x) (halfHeight t),B.val⟫| ≤
      (512*‖z‖*‖B.val‖ + 1024*C*(δ^3)⁻¹) * r.val^(-1+κ) := by
  let R := quarterAperture r
  obtain ⟨n,hn,hN,hsmall⟩ := extrapolation_order r.property hr hκ hδ.le hδκ
  let T (j : Fin (n+1)) := rowHeight R t δ hδ.le j
  let P (j : Fin (n+1)) :=
    ⟪emission s h d z ((T j).val • e+x) (halfHeight (T j)),B.val⟫
  let A := C*((n:ℝ)^3*((δ*R.val)^3)⁻¹)*r.val^(2+2*κ)
  have hr0 : 0 < r.val := r.property
  have hR : 0 < R.val := R.property
  have hR₁ : R.val ≤ 1 := by
    change r.val/4 ≤ 1
    linarith only [hr,hr0]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hstep : 0 < δ*R.val/(n:ℝ) := div_pos (mul_pos hδ R.property) (Nat.cast_pos.mpr hn)
  have hbound (j : Fin (n+1)) (hj : j ≠ 0) : |P j| ≤ A := by
    have htop : (T j).val ≤ 2*δ*R.val := by
      apply (div_le_iff₀ R.property).mp
      change (rowHeight R t δ hδ.le j).val/R.val ≤ 2*δ
      rw [rowHeight_div hδ.le hn]
      have hj' : (j.val:ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      have hd := mul_le_mul_of_nonneg_right hj' (show 0 ≤ δ/(n:ℝ) by positivity)
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hd
      linarith only [hd,(div_le_iff₀ R.property).mpr ht]
    have hg : ((T j).val^3)⁻¹ ≤ (n:ℝ)^3*((δ*R.val)^3)⁻¹ := by
      have hmono := inv_anti₀ (pow_pos hstep 3)
        (pow_le_pow_left₀ hstep.le (rowHeight_lower (t := t) hδ.le j hj) 3)
      refine hmono.trans_eq ?_
      rw [div_pow,inv_div,div_eq_mul_inv]
    exact (hCauchy (T j) htop).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hC) (by positivity))
  have hfirst := difference_first P hA hbound
  have hz0 : T 0 = t := rowHeight_zero R t hδ.le n
  have hdiff := axial_difference s h ho hR₁ hd₀ hd hz hl he hδ.le hδ' hn ht B
  have hc : |P 0| ≤ 8*((R.val^3)⁻¹*‖z‖)*(8*δ)^n*‖B.val‖ + (2:ℝ)^n*A :=
    hfirst.trans (add_le_add hdiff le_rfl)
  change |⟪emission s h d z ((T 0).val • e+x) (halfHeight (T 0)),B.val⟫| ≤ _ at hc
  rw [hz0] at hc
  have hR_eq : (R.val^3)⁻¹ = 64*r.val^(-3:ℝ) := by
    change ((r.val/4)^3)⁻¹ = _
    rw [Real.rpow_neg r.property.le,show (3:ℝ) = ↑(3:ℕ) from rfl,Real.rpow_natCast,
      div_pow,inv_div,div_eq_mul_inv]
    norm_num
  have hrem : 8*((R.val^3)⁻¹*‖z‖)*(8*δ)^n*‖B.val‖ ≤
      (512*‖z‖*‖B.val‖)*r.val^(-1+κ) := by
    rw [hR_eq]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 8*(64*r.val^(-3:ℝ)*‖z‖) by positivity))
      (norm_nonneg (B.val))
    refine hh.trans_eq ?_
    have hp : r.val^(-3:ℝ)*r.val^(2+κ) = r.val^(-1+κ) := by
      rw [← Real.rpow_add r.property]
      congr 1
      ring
    calc
      _ = (512*‖z‖*‖B.val‖)*(r.val^(-3:ℝ)*r.val^(2+κ)) := by ring
      _ = _ := congrArg _ hp
  have htail : (2:ℝ)^n*A ≤ (1024*C*(δ^3)⁻¹)*r.val^(-1+κ) := by
    rw [show A = C*((n:ℝ)^3*((δ*R.val)^3)⁻¹)*r.val^(2+2*κ) from rfl,
      mul_pow,mul_inv,hR_eq]
    calc
      _ = ((2:ℝ)^n*(n:ℝ)^3) * (64*C*(δ^3)⁻¹*r.val^(-3:ℝ)*r.val^(2+2*κ)) := by ring
      _ ≤ (16*r.val^(-κ)) * (64*C*(δ^3)⁻¹*r.val^(-3:ℝ)*r.val^(2+2*κ)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (1024*C*(δ^3)⁻¹)*(r.val^(-κ)*r.val^(-3:ℝ)*r.val^(2+2*κ)) := by ring
      _ = _ := by
        have hp : r.val^(-κ)*r.val^(-3:ℝ)*r.val^(2+2*κ) = r.val^(-1+κ) := by
          rw [← Real.rpow_add r.property,← Real.rpow_add r.property]
          congr 1
          ring
        exact congrArg _ hp
  exact (hc.trans (add_le_add hrem htail)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
