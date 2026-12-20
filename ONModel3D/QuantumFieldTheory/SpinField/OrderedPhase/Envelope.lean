module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh

/-! Uniform sums of vector Schwartz samples. A physical unit tile contains
at most R³ sites, and its spatial weight is summable independently of R.
The same constant bounds the first and second powers of the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (tileIndex latticePoint)
open Critical (Spacing meshRadius meshRadius_pos meshRadius_eq_floor card_tile_le blockWeight
  blockWeight_pos summable_blockWeight blockWeight_bound)

variable {N : ℕ+} {R : Scale}

def sampleConstant : ℝ := (∑' k, blockWeight k) * 2^3

theorem sampleConstant_pos : 0 < sampleConstant :=
  mul_pos (summable_blockWeight.tsum_pos (fun k => (blockWeight_pos k).le) 0
    (blockWeight_pos 0)) (by positivity)

theorem norm_le_sampleSeminorm (f : SpinTest N) (y : Point 2) :
    ‖f y‖ ≤ sampleSeminorm N f := by
  rw [sampleSeminorm,add_apply]
  exact (SchwartzMap.norm_le_seminorm ℝ f y).trans (le_add_of_nonneg_right (apply_nonneg _ f))

private theorem norm_sample_decay (f : SpinTest N) (y : Point 2) :
    (1 + ‖y‖)^4 * ‖f y‖ ≤ 2^3 * sampleSeminorm N f := by
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg y) 4)
    (norm_nonneg (f y))).trans ?_
  rw [mul_assoc,one_pow,add_mul,one_mul,sampleSeminorm,add_apply]
  exact mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.norm_le_seminorm ℝ f y)
    (SchwartzMap.norm_pow_mul_le_seminorm ℝ f 4 y)) (by positivity)

private theorem sum_tile_weight {n : ℕ} (hn : 0 < n) (S : Finset Site) :
    ∑ x ∈ S, blockWeight (tileIndex n x) ≤ (n : ℝ)^3 * ∑' k, blockWeight k := by
  let K := S.image (tileIndex n)
  have hm : ∀ x ∈ S, tileIndex n x ∈ K := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (summable_blockWeight.sum_le_tsum K (fun k _ => (blockWeight_pos k).le)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let T := S.filter fun x => tileIndex n x = k
  have hk : ∀ x ∈ T, tileIndex n x = k := fun x hx => (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ _ ∈ T, blockWeight k :=
      Finset.sum_congr rfl fun x hx => congrArg blockWeight (hk x hx)
    _ = T.card * blockWeight k := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_tile_le hn hk) (blockWeight_pos k).le

theorem sum_norm_sample_le (hR : 1 ≤ R.val) (f : SpinTest N) (S : Finset Site) :
    ∑ x ∈ S, ‖f (samplePoint R x)‖ ≤ sampleConstant * R.val^3 * sampleSeminorm N f := by
  let a : Spacing := ⟨R.val⁻¹,inv_pos.mpr R.property⟩
  have ha : (meshRadius a : ℝ) ≤ R.val := by
    rw [meshRadius_eq_floor (inv_le_one_of_one_le₀ hR : a.val ≤ 1)]
    change (⌊R.val⁻¹⁻¹⌋₊ : ℝ) ≤ R.val
    rw [inv_inv]
    exact Nat.floor_le R.property.le
  have hb (x : Site) : ‖f (samplePoint R x)‖ ≤
      blockWeight (tileIndex (meshRadius a) x) * (2^3 * sampleSeminorm N f) := by
    have hp : samplePoint R x = latticePoint a.val x := by
      funext i
      simp [a,samplePoint,latticePoint,div_eq_mul_inv,mul_comm]
    rw [hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (blockWeight_bound a x)
      (mul_nonneg (by positivity) (apply_nonneg _ _)))
    rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
    exact norm_sample_decay f _
  refine (Finset.sum_le_sum (fun x _ => hb x)).trans ?_
  rw [← Finset.sum_mul]
  have hc := (sum_tile_weight (meshRadius_pos a) S).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 3)
      (tsum_nonneg fun k => (blockWeight_pos k).le))
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by positivity) (apply_nonneg _ _))).trans_eq ?_
  unfold sampleConstant
  ring

private theorem norm_sample_sq_le (R : Scale) (f : SpinTest N) (x : Site) :
    ‖f (samplePoint R x)‖^2 ≤ ‖f (samplePoint R x)‖ * sampleSeminorm N f := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left (norm_le_sampleSeminorm f _) (norm_nonneg _)

theorem sum_norm_sample_sq_le (hR : 1 ≤ R.val) (f : SpinTest N) (S : Finset Site) :
    ∑ x ∈ S, ‖f (samplePoint R x)‖^2 ≤ sampleConstant * R.val^3 * (sampleSeminorm N f)^2 := by
  refine (Finset.sum_le_sum (fun x _ => norm_sample_sq_le R f x)).trans ?_
  rw [← Finset.sum_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_norm_sample_le hR f S) (apply_nonneg _ _)

theorem summable_norm_sample_sq (R : Scale) (f : SpinTest N) :
    Summable fun x => ‖f (samplePoint R x)‖^2 :=
  ((summable_norm_sample R f).mul_right (sampleSeminorm N f)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (norm_sample_sq_le R f)

theorem tsum_norm_sample_le (hR : 1 ≤ R.val) (f : SpinTest N) :
    ∑' x, ‖f (samplePoint R x)‖ ≤ sampleConstant * R.val^3 * sampleSeminorm N f :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (sum_norm_sample_le hR f)

theorem tsum_norm_sample_sq_le (hR : 1 ≤ R.val) (f : SpinTest N) :
    ∑' x, ‖f (samplePoint R x)‖^2 ≤ sampleConstant * R.val^3 * (sampleSeminorm N f)^2 :=
  Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (sum_norm_sample_sq_le hR f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
