module

public import ONModel3D.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Tail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Below the volume exponent a row of inverse powers over a box
grows at most like the corresponding power of its side. Split the
power between the coordinates and sum each line by Bernoulli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Finset

private theorem line {r : ℝ} (h₀ : 0 < r) (h₁ : r ≤ 1) (L : ℕ) :
    ∑ m ∈ range (L+1), ((m:ℝ)+1)^(r-1) ≤ r⁻¹ * ((L:ℝ)+1)^r := by
  induction L with
  | zero =>
    simp only [zero_add,range_one,sum_singleton,Nat.cast_zero,Real.one_rpow,mul_one]
    exact one_le_inv₀ h₀ |>.mpr h₁
  | succ L ih =>
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    push_cast
    let t := (L:ℝ)+1+1
    have ht : 0 < t := by positivity
    have hs : ((L:ℝ)+1) = t*(1+(-t⁻¹)) := by
      unfold t
      field_simp
      ring
    have hb : (1+(-t⁻¹))^r ≤ 1+r*(-t⁻¹) := by
      refine rpow_one_add_le_one_add_mul_self ?_ h₀.le h₁
      rw [neg_le_neg_iff]
      exact inv_le_one_of_one_le₀ (by unfold t; linarith only [Nat.cast_nonneg (α := ℝ) L])
    have hp : 0 ≤ 1+(-t⁻¹) := by
      rw [← sub_eq_add_neg,sub_nonneg]
      exact inv_le_one_of_one_le₀ (by unfold t; linarith only [Nat.cast_nonneg (α := ℝ) L])
    have hh : ((L:ℝ)+1)^r ≤ t^r - r*t^(r-1) := by
      rw [hs,Real.mul_rpow ht.le hp,Real.rpow_sub ht,Real.rpow_one]
      refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le r)).trans_eq ?_
      field_simp
      ring
    change r⁻¹*((L:ℝ)+1)^r + t^(r-1) ≤ r⁻¹*t^r
    refine (add_le_add (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h₀.le)) le_rfl).trans_eq ?_
    field_simp
    ring

theorem row_growth {p : ℝ} (h₀ : 0 < p) (h₁ : p < 3) :
    ∃ C ≥ (0:ℝ), ∀ L : ℕ, ∑ i ∈ box L, (1+‖i‖)^(-p) ≤ C * ((L:ℝ)+1)^(3-p) := by
  let r := 1-p/3
  have hr₀ : 0 < r := by unfold r; linarith only [h₁]
  have hr₁ : r ≤ 1 := by unfold r; linarith only [h₀]
  let f (z : ℤ) := (1+|(z:ℝ)|)^(r-1)
  have hf (z : ℤ) : 0 ≤ f z := Real.rpow_nonneg (by positivity) _
  refine ⟨(2*r⁻¹)^3,by positivity,fun L => ?_⟩
  have hz : ∑ z ∈ Icc (-(L:ℤ)) L, f z ≤ 2*(r⁻¹ * ((L:ℝ)+1)^r) := by
    let U := (range (L+1)).image (fun m : ℕ => (m:ℤ))
    let V := (range (L+1)).image (fun m : ℕ => -(m:ℤ))
    have hs : Icc (-(L:ℤ)) L ⊆ U ∪ V := by
      intro z hz
      obtain ⟨h₂,h₃⟩ := mem_Icc.mp hz
      rcases le_total 0 z with h | h
      · exact mem_union_left _ (mem_image.mpr ⟨z.toNat,mem_range.mpr (by omega),by omega⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(-z).toNat,mem_range.mpr (by omega),by omega⟩)
    have hu : ∑ z ∈ U, f z = ∑ m ∈ range (L+1), ((m:ℝ)+1)^(r-1) := by
      rw [sum_image (fun _ _ _ _ h => by exact_mod_cast h)]
      refine sum_congr rfl fun m _ => ?_
      simp only [f,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),add_comm]
    have hv : ∑ z ∈ V, f z = ∑ m ∈ range (L+1), ((m:ℝ)+1)^(r-1) := by
      rw [sum_image (fun _ _ _ _ h => by exact_mod_cast neg_injective h)]
      refine sum_congr rfl fun m _ => ?_
      simp only [f,Int.cast_neg,abs_neg,Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),add_comm]
    refine (sum_le_sum_of_subset_of_nonneg hs fun z _ _ => hf z).trans ?_
    have hw := sum_union_inter (s₁ := U) (s₂ := V) (f := f)
    have hq := sum_nonneg (s := U ∩ V) fun z _ => hf z
    have hl := line hr₀ hr₁ L
    linarith only [hw,hq,hu,hv,hl]
  have hb : box L = Fintype.piFinset (fun _ : Fin 3 => Icc (-(L:ℤ)) L) := rfl
  have hp (i : Site) : (1+‖i‖)^(-p) ≤ ∏ j : Fin 3, f (i j) := by
    have he : (1+‖i‖)^(-p) = ∏ _j : Fin 3, (1+‖i‖)^(r-1) := by
      rw [prod_const,card_univ,Fintype.card_fin,← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      unfold r
      push_cast
      ring
    rw [he]
    refine prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _) fun j _ => ?_
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith only [hr₁])
    have := norm_le_pi_norm i j
    rw [Int.norm_eq_abs] at this
    exact add_le_add le_rfl this
  refine (sum_le_sum fun i _ => hp i).trans ?_
  rw [hb,← prod_univ_sum,prod_const,card_univ,Fintype.card_fin]
  refine (pow_le_pow_left₀ (sum_nonneg fun z _ => hf z) hz 3).trans_eq ?_
  rw [← mul_assoc,mul_pow,← Real.rpow_natCast (((L:ℝ)+1)^r),← Real.rpow_mul (by positivity)]
  congr 2
  unfold r
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
