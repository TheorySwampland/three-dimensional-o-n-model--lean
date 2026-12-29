module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Product.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing a vertex releases its entire row. The sum of column
charges is at most one per remaining row, including zero weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset

variable {ι : Type} [DecidableEq ι] {K : ι → ι → ℝ} {B : ι → ℝ}

private theorem flip (g : ι → ι → ℝ) (S : Finset ι) :
    (∑ j ∈ S, ∑ i ∈ S.erase j, g i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, g i j := by
  calc
    _ = ∑ j ∈ S, ((∑ i ∈ S, g i j) - g j j) := by
      exact sum_congr rfl fun j hj => sum_erase_eq_sub (f := fun i => g i j) hj
    _ = _ := by
      rw [sum_sub_distrib,sum_comm,← sum_sub_distrib]
      exact sum_congr rfl fun i hi => (sum_erase_eq_sub (f := fun j => g i j) hi).symm

private theorem delete (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hB : ∀ i, 0 ≤ B i) (S : Finset ι) {j : ι} (hj : j ∈ S) :
    (2 - ∑ i ∈ S.erase j, K i j / (1 + ∑ k ∈ S.erase i, K i k)) *
        (∏ i ∈ S, B i * (1 + ∑ k ∈ S.erase i, K i k)) ≤
      2 * B j * (1+∑ i ∈ S.erase j, K i j)^2 *
        (∏ i ∈ S.erase j, B i * (1+∑ k ∈ (S.erase j).erase i, K i k)) := by
  let F := fun i => 1+∑ k ∈ S.erase i, K i k
  let G := fun i => 1+∑ k ∈ (S.erase j).erase i, K i k
  let V := 1+∑ i ∈ S.erase j, K i j
  have hm : 1 ≤ V := le_add_of_nonneg_right (sum_nonneg fun i _ => hK i j)
  have hv : 0 ≤ V := zero_le_one.trans hm
  have he : F j = V := congrArg (1+·) (sum_congr rfl fun i _ => hs j i)
  have hfg (i) (hi : i ∈ S.erase j) : F i = G i + K i j := by
    have hi' := (mem_erase.mp hi).1
    have hji := mem_erase.mpr ⟨hi'.symm,hj⟩
    unfold F G
    have heq : (S.erase j).erase i = (S.erase i).erase j := by
      ext k
      simp only [mem_erase]
      tauto
    rw [heq,add_assoc,sum_erase_add _ _ hji]
  have hg (i) : 1 ≤ G i := le_add_of_nonneg_right (sum_nonneg fun _ _ => hK i _)
  have hu := increments hB hg (fun i => hK i j) (S.erase j)
  have hd : (∑ i ∈ S.erase j, K i j / F i) =
      ∑ i ∈ S.erase j, K i j / (G i+K i j) :=
    sum_congr rfl fun i hi => by rw [hfg i hi]
  have hp : (∏ i ∈ S.erase j, B i * F i) =
      ∏ i ∈ S.erase j, B i * (G i + K i j) :=
    prod_congr rfl fun i hi => by rw [hfg i hi]
  change (2-∑ i ∈ S.erase j, K i j / F i) * (∏ i ∈ S, B i * F i) ≤
    2*B j*V^2 * (∏ i ∈ S.erase j, B i * G i)
  rw [← mul_prod_erase S (fun i => B i * F i) hj,hp,he,hd,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (hB j) hv)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ =>
    mul_nonneg (hB i) (zero_le_one.trans (hg i)))
  calc
    _ ≤ B j * V * (2*V) := mul_le_mul_of_nonneg_left
      (by unfold V at hm ⊢; linarith only [hm]) (mul_nonneg (hB j) hv)
    _ = _ := by ring

/-- A single deletion inequality without division by any site weight. -/
theorem erase (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hB : ∀ i, 0 ≤ B i) (S : Finset ι) :
    (S.card:ℝ) * (∏ i ∈ S, B i * (1 + ∑ j ∈ S.erase i, K i j)) ≤
      ∑ j ∈ S, 2*B j*(1+∑ i ∈ S.erase j, K i j)^2 *
        (∏ i ∈ S.erase j, B i * (1+∑ k ∈ (S.erase j).erase i, K i k)) := by
  let F := fun i => 1 + ∑ j ∈ S.erase i, K i j
  have hF (i) : 1 ≤ F i := le_add_of_nonneg_right (sum_nonneg fun j _ => hK i j)
  have hv : ∑ j ∈ S, ∑ i ∈ S.erase j, K i j / F i ≤ S.card := by
    rw [flip (fun i j => K i j / F i)]
    calc
      _ ≤ ∑ _i ∈ S, (1:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        simp only [div_eq_mul_inv,← sum_mul]
        rw [← div_eq_mul_inv]
        exact (div_le_one (zero_lt_one.trans_le (hF i))).mpr
          (le_add_of_nonneg_left zero_le_one)
      _ = _ := by simp
  refine le_trans ?_ (sum_le_sum fun j hj => delete hK hs hB S hj)
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hv]) (prod_nonneg fun i _ =>
    mul_nonneg (hB i) (zero_le_one.trans (hF i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
