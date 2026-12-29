module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The high finite difference of axial insertions is small
against every observation outside the common sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress
open QFTInfra.Foundation (Point radius)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2} {R t : Spacing} {δ : ℝ} {n : ℕ}

def rowHeight (R t : Spacing) (δ : ℝ) (hδ : 0 ≤ δ) {n : ℕ} (j : Fin (n+1)) : Spacing :=
  ⟨t.val+j.val*(δ*R.val/(n:ℝ)),add_pos_of_pos_of_nonneg t.property
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hδ R.property.le) (Nat.cast_nonneg _)))⟩

theorem rowHeight_zero (R t : Spacing) (hδ : 0 ≤ δ) (n : ℕ) :
    rowHeight R t δ hδ (0 : Fin (n+1)) = t :=
  Subtype.ext (by simp [rowHeight])

theorem rowHeight_div {j : Fin (n+1)} (hδ : 0 ≤ δ) (hn : 0 < n) :
    (rowHeight R t δ hδ j).val/R.val = t.val/R.val + (j.val:ℝ)*(δ/(n:ℝ)) := by
  dsimp only [rowHeight]
  field_simp [R.property.ne',Nat.cast_ne_zero.mpr hn.ne']

theorem rowHeight_small (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/16) (hn : 0 < n)
    (ht : t.val ≤ δ*R.val) (j : Fin (n+1)) :
    (rowHeight R t δ hδ j).val < R.val/4 := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hj : (j.val:ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
  have hh := mul_le_mul_of_nonneg_right hj (div_nonneg hδ hN.le)
  rw [mul_div_cancel₀ _ hN.ne'] at hh
  have h₀ := (div_le_iff₀ R.property).mpr ht
  have ht' : (rowHeight R t δ hδ j).val/R.val < 1/4 := by
    rw [rowHeight_div hδ hn]
    linarith only [hh,h₀,hδ']
  exact (div_lt_iff₀ R.property).mp ht' |>.trans_eq (by ring)

theorem rowHeight_lower (hδ : 0 ≤ δ) (j : Fin (n+1)) (hj : j ≠ 0) :
    δ*R.val/(n:ℝ) ≤ (rowHeight R t δ hδ j).val := by
  have h : (1:ℝ) ≤ j.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun he => hj (Fin.ext he))
  have hh := mul_le_mul_of_nonneg_right h (div_nonneg (mul_nonneg hδ R.property.le) (Nat.cast_nonneg n))
  rw [one_mul] at hh
  exact hh.trans (le_add_of_nonneg_left t.property.le)

theorem ray_difference (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/16) (hn : 0 < n)
    (ht : t.val ≤ δ*R.val) (B : Radial.exterior s x R) :
    |∑ j : Fin (n+1), differenceWeight n j.val *
      ⟪insertion s h z ((rowHeight R t δ hδ j).val • e + x) (halfHeight (rowHeight R t δ hδ j)),
        B.val⟫| ≤ 8*((R.val^3)⁻¹*‖z‖)*(8*δ)^n*‖B.val‖ := by
  let T (j : Fin (n+1)) := rowHeight R t δ hδ j
  let v (j : Fin (n+1)) := (T j).val/R.val
  let V (j : Fin (n+1)) := rayState s h z x e R (T j) he (rowHeight_small hδ hδ' hn ht j)
  let c (j : Fin (n+1)) := differenceWeight n j.val
  let M := (R.val^3)⁻¹*‖z‖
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
  have hGram (i j : Fin (n+1)) : ⟪V i,V j⟫ = M^2 * ((1-v i*v j)^6)⁻¹ := by
    rw [show ⟪V i,V j⟫ = _ from ray_kernel s h ho hz hl he (rowHeight_small hδ hδ' hn ht i)
      (rowHeight_small hδ hδ' hn ht j)]
    simp only [v,M,T,div_mul_div_comm,mul_pow,inv_pow,← pow_mul,pow_two R.val,Nat.reduceMul]
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (pow_nonneg R.property.le _)) (norm_nonneg _)
  have hnV : ‖∑ j, c j • V j‖ ≤ 8*M*(8*δ)^n :=
    kernel_difference_bound Finset.univ V c v n hM hδ hδ'
      (fun i _ => hv i) hc hm (fun i _ j _ => hGram i j)
  have hpair (j : Fin (n+1)) :
      ⟪insertion s h z ((T j).val • e+x) (halfHeight (T j)),B.val⟫ =
        ⟪V j,Radial.outward s x R B⟫ :=
    Radial.pairing s x R (rayObservation s h z x e R (T j) he
      (rowHeight_small hδ hδ' hn ht j)) B
  change |∑ j, c j * ⟪insertion s h z ((T j).val • e + x) (halfHeight (T j)),B.val⟫| ≤ _
  simp_rw [hpair,← real_inner_smul_left,← sum_inner]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul hnV (Radial.outward_norm ..) (norm_nonneg _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
