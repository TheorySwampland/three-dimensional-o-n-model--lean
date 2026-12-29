module

public import ONModel3D.StatisticalMechanics.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control in spin chord length for a true finite-window density.
Each interior spin can move the energy on at most six incident bonds. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open StatisticalMechanics Finset
open scoped InnerProductSpace

private theorem link_variation (a b c d : Spin 2) :
    |⟪a.val,b.val⟫_ℝ - ⟪c.val,d.val⟫_ℝ| ≤ ‖a.val-c.val‖ + ‖b.val-d.val‖ := by
  refine (abs_sub_le _ ⟪c.val,b.val⟫_ℝ _).trans ?_
  rw [← inner_sub_left,← inner_sub_right]
  refine add_le_add ((abs_real_inner_le_norm ..).trans_eq ?_)
    ((abs_real_inner_le_norm ..).trans_eq ?_)
  · rw [mem_sphere_zero_iff_norm.mp b.property,mul_one]
  rw [mem_sphere_zero_iff_norm.mp c.property,one_mul]

private theorem endpoint_sum (W : Finset Site) (d : Site → ℝ) (hd : ∀ i ∉ W, d i = 0) :
    (∑ e ∈ incidentBonds W, (d e.1 + d (target e))) = 6 * ∑ i ∈ W, d i := by
  let E := W ×ˢ (univ : Finset (Fin 3))
  let φ := fun e : Site × Fin 3 => (e.1 - Pi.single e.2 1, e.2)
  have he : E ⊆ incidentBonds W := subset_union_left
  have hi : E.image φ ⊆ incidentBonds W := subset_union_right
  have hφ (e) : target (φ e) = e.1 := sub_add_cancel ..
  have hs : (∑ e ∈ incidentBonds W, d e.1) = ∑ e ∈ E, d e.1 := by
    refine (sum_subset he fun e _ hn => hd _ fun hm => hn ?_).symm
    exact mem_product.mpr ⟨hm,mem_univ _⟩
  have ht : (∑ e ∈ incidentBonds W, d (target e)) = ∑ e ∈ E, d e.1 := by
    rw [← sum_subset hi (f := fun e => d (target e)) (fun e _ hn => hd _ fun hm =>
      hn (mem_image.mpr ⟨(target e,e.2),mem_product.mpr ⟨hm,mem_univ _⟩,
        by simp [φ,target]⟩))]
    rw [sum_image]
    · simp only [hφ]
    intro e _ f _ hef
    have ht := congrArg Prod.snd hef
    exact Prod.ext ((hφ e).symm.trans ((congrArg target hef).trans (hφ f)))
      ht
  rw [sum_add_distrib,hs,ht]
  simp only [E,sum_product,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  ring

theorem distance (β : ℝ) (W : Finset Site) (σ : SpinConfiguration 2) (x y : Pattern 2 W) :
    |Real.log (weight β W (fun i => (σ i).val) x) -
        Real.log (weight β W (fun i => (σ i).val) y)| ≤
      6 * |β| * ∑ i, ‖(x i).val - (y i).val‖ := by
  let X := fillRegion W σ x
  let Y := fillRegion W σ y
  let d := fun i => ‖(X i).val - (Y i).val‖
  have hd (i) (hi : i ∉ W) : d i = 0 := by simp [d,X,Y,fillRegion,hi]
  have he : (∑ i ∈ W, d i) = ∑ i, ‖(x i).val - (y i).val‖ := by
    rw [← sum_coe_sort W]
    simp [d,X,Y,fillRegion]
  let E (Z : SpinConfiguration 2) := fun e : Site × Fin 3 =>
    ⟪(Z e.1).val,(Z (target e)).val⟫_ℝ
  have hw (z : Pattern 2 W) :
      Real.log (weight β W (fun i => (σ i).val) z) =
        β * ∑ e ∈ incidentBonds W, E (fillRegion W σ z) e := by
    simp only [weight,Real.log_exp]
    congr 1
    exact sum_congr rfl fun e _ => by simp [E,fillRegion,target,apply_dite Subtype.val]
  rw [hw,hw,← mul_sub,abs_mul,← sum_sub_distrib,mul_comm 6,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) (abs_nonneg _)
  rw [← he,← endpoint_sum W d hd]
  exact sum_le_sum fun e _ => link_variation (X _) (X _) (Y _) (Y _)

private theorem one_sided {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ |Real.log a - Real.log b| * (a+b) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at hh
  refine le_trans (b := (Real.log a - Real.log b) * a) ?_ ?_
  · linarith only [hh]
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right hb.le) ha.le (abs_nonneg _)

theorem density_distance (β : ℝ) (W : Finset Site) (σ : SpinConfiguration 2) (x y : Pattern 2 W) :
    |conditionalDensity β W σ x - conditionalDensity β W σ y| ≤
      (6 * |β| * ∑ i, ‖(x i).val - (y i).val‖) *
        (conditionalDensity β W σ x + conditionalDensity β W σ y) := by
  have hx := conditionalDensity_pos β W σ x
  have hy := conditionalDensity_pos β W σ y
  have hh := one_sided hy hx
  rw [abs_sub_comm,add_comm] at hh
  refine (abs_sub_le_iff.mpr ⟨one_sided hx hy,hh⟩).trans
    (mul_le_mul_of_nonneg_right ?_ (add_pos hx hy).le)
  have hz := partition_pos β W (fun i => (σ i).val)
  have hw (z : Pattern 2 W) : 0 < weight β W (fun i => (σ i).val) z := Real.exp_pos _
  rw [conditionalDensity,conditionalDensity,Real.log_div (hw x).ne' hz.ne',
    Real.log_div (hw y).ne' hz.ne',sub_sub_sub_cancel_right]
  exact distance β W σ x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
