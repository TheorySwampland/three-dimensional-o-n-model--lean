module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Sum.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Product.Column
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! # Summing the row charges

On the k-th layer scale every entry by 1/k. The normalized product
then has a factorial gain which pays for restoring the k row factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset

theorem total {ι : Type} [DecidableEq ι] {B : ι → ℝ} {K : ι → ι → ℝ} {M : ℝ}
    (I : Finset ι) (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hB : ∀ i, 0 ≤ B i) (hm : ∑ i ∈ I, B i ≤ M)
    (he : ∀ j ∈ I, (∑ i ∈ I, B i * (K i j)^2) ≤ M)
    (hM : 8*Real.exp 1*M ≤ 1/2) :
    (∑ S ∈ I.powerset.erase ∅, ∏ i ∈ S, B i * (1 + ∑ j ∈ S.erase i, K i j)) ≤
      16*Real.exp 1*M := by
  have hp : 0 ≤ M := (sum_nonneg (fun i _ => hB i)).trans hm
  let x := 8*M*Real.exp 1
  have hx : x = 8*Real.exp 1*M := by unfold x; ring
  refine le_trans (positive_sum I _ (show 0 ≤ x by unfold x; positivity)
    (hx.le.trans hM) ?_) (by rw [hx]; exact le_of_eq (by ring))
  intro k hk
  let L (i j : ι) := K i j / (k:ℝ)
  let W (S : Finset ι) := ∏ i ∈ S, B i * (1 + ∑ j ∈ S.erase i, L i j)
  let P (T : Finset ι) (j : ι) := 2 * B j * (1 + ∑ i ∈ T, L i j)^2
  have hL (i j) : 0 ≤ L i j := div_nonneg (hK ..) (Nat.cast_nonneg _)
  have hw (S) : 0 ≤ W S := prod_nonneg fun i _ =>
    mul_nonneg (hB i) (add_nonneg zero_le_one (sum_nonneg fun j _ => hL i j))
  apply recover I _ (by positivity : (0:ℝ) ≤ 8*M) k W
  · intro S hS
    unfold W
    rw [show (k:ℝ)^k = ∏ _i ∈ S, (k:ℝ) by rw [prod_const,(mem_powersetCard.mp hS).2],
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (hB i)
      (add_nonneg zero_le_one (sum_nonneg fun j _ => hK i j))) (fun i _ => ?_)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hB i)
    unfold L
    rw [← sum_div,mul_add,mul_one,mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne']
    exact add_le_add (by exact_mod_cast hk) le_rfl
  exact factorial_step I W P _ (by positivity) hw (by simp [W])
    (erase hL (fun i j => by unfold L; rw [hs i j]) hB) k
    (column I hK hs hB hm he hk) k le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
