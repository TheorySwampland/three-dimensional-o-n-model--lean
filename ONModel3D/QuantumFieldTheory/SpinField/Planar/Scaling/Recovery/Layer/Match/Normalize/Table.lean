module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalization followed by a fixed Lipschitz probability table
is again a fixed Lipschitz table on the enlarged input space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open UniqueCFT.Report (Law)
open Draw (Stable)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {t K : ℝ}

theorem read_bounded (ht : 0 < t) (x : Slot I J → ℝ) (i : I) :
    |read t x i| ≤ t⁻¹ := by
  have h := ht.trans_le (le_scale t x)
  rw [read,abs_div,abs_of_pos h,div_le_iff₀ h,← div_eq_inv_mul,le_div_iff₀ ht,mul_comm]
  exact main_le ht x i

theorem read_lipschitz (ht : 0 < t) (ht' : t ≤ 1) (x y : Slot I J → ℝ) :
    ‖read t y - read t x‖ ≤ (1+t⁻¹) / t * (Fintype.card (Slot I J):ℝ) * ‖y-x‖ := by
  let d := ∑ i, |x i-y i|
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx := ht.trans_le (le_scale t x)
  have hy := ht.trans_le (le_scale t y)
  have he : d ≤ (Fintype.card (Slot I J):ℝ) * ‖y-x‖ := by
    rw [← Finset.card_univ,← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i _
    simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm (y i)] using
      norm_le_pi_norm (y-x) i
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ (1+t⁻¹)/t by positivity))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hid : read t y i - read t x i =
      ((main y i - main x i) + read t x i * (scale t x - scale t y))/scale t y := by
    unfold read
    field_simp
    ring
  have hm : |main y i-main x i| ≤ d := by
    rw [abs_sub_comm]
    exact Finset.single_le_sum (f := fun j => |x j-y j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (Sum.inl i : Slot I J))
  rw [Pi.sub_apply,Real.norm_eq_abs,hid,abs_div,abs_of_pos hy]
  refine (div_le_div₀ (by positivity) ?_ ht (le_scale t y)).trans_eq
    (show (d + t⁻¹ * d)/t = (1+t⁻¹)/t*d by ring)
  · refine (abs_add_le ..).trans (add_le_add hm ?_)
    rw [abs_mul]
    exact mul_le_mul (read_bounded ht x i)
      (size_lipschitz (weight_nonneg I J t) (weight_le I J ht ht') ht x y)
      (abs_nonneg _) (by positivity)

def table (J : Type) [Fintype J] (t : ℝ) (T : (I → ℝ) → Law A)
    (x : Slot I J → ℝ) := T (read t x)

theorem stable (J : Type) [Fintype J] {T : (I → ℝ) → Law A} (h : Stable T K)
    (ht : 0 < t) (ht' : t ≤ 1) :
    Stable (table J t T) (K * ((1+t⁻¹) / t * Fintype.card (Slot I J))) := by
  refine ⟨mul_nonneg h.nonneg (by positivity),?_⟩
  intro x y
  rw [mul_assoc K]
  exact (h.bound ..).trans (mul_le_mul_of_nonneg_left
    (read_lipschitz ht ht' x y) h.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
end
