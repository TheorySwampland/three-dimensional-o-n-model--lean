module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Boundary.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the shallow part of foldcharge.md (2). Only the layers up to
the stopping depth are counted, producing the factor √(l/R) even
when the outer cube is much larger than the boundary region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent card_adjacent)

variable {ν : State} {R l : ℕ}

private theorem shallow_layers (e : Side) (hR : 0 < R) (hl : 1 ≤ l) :
    ∑ x ∈ box R with layer R e x ≤ l, (√((layer R e x : ℝ) + 1))⁻¹ ≤
      36 * (R:ℝ)^2 * √(l:ℝ) := by
  let s := (box R).filter fun x => layer R e x ≤ l
  have hm : ∀ x ∈ s, layer R e x ∈ Finset.range (l+1) :=
    fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
  have hcard (k : ℕ) : ((s.filter fun x => layer R e x = k).card : ℝ) ≤ (3 * (R:ℝ))^2 := by
    have hs : s ⊆ box R := Finset.filter_subset _ _
    have hc := (Finset.card_le_card (Finset.filter_subset_filter
      (fun x => layer R e x = k) hs)).trans (layer_card R e k)
    refine (Nat.cast_le.mpr hc).trans ?_
    have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2
  have hsq : √((l+1:ℕ) : ℝ) ≤ 2 * √(l:ℝ) := by
    have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith only [h]
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ Finset.range (l+1), (3 * (R:ℝ))^2 * (√((k:ℝ) + 1))⁻¹ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => (√((k:ℝ) + 1))⁻¹)
        (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard k) (by positivity)
    _ ≤ (3 * (R:ℝ))^2 * (2 * (2 * √(l:ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((sqrt_sum _).trans
        (mul_le_mul_of_nonneg_left hsq zero_le_two)) (by positivity)
    _ = _ := by ring

theorem boundary (hν : IsFreeBoundaryState betaChi ν) : Boundary ν := by
  obtain ⟨B, hB, hedge⟩ := boundary_edge hν
  refine ⟨6 * B * 36, by positivity, fun R hR l hl hlR e => ?_⟩
  have hr : 0 < R := by omega
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hH := zero_lt_one.trans_le (one_le_prefixMaximum hν hr)
  have hP := power_pos hr
  let A := B * prefixMaximum ν R ^ 3 / (R * power R ^ 2)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    shallow ν R l e ≤ ∑ x ∈ box R with layer R e x ≤ l,
        6 * (A * (√((layer R e x : ℝ) + 1))⁻¹) := by
      rw [shallow, Finset.sum_filter]
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases hk : layer R e x ≤ l
      · rw [ite_eq_left hk]
        refine (Finset.sum_le_card_nsmul _ _ (A * (√((layer R e x : ℝ)+1))⁻¹) ?_).trans ?_
        · intro y hy
          split
          · exact hedge R hR l hl hlR e x hx y hy (by assumption)
          · positivity
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_adjacent x) (by positivity)
      · rw [ite_eq_right hk]
        refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
        exact ite_eq_right fun hd => hk ((layer_le_depth e hx hy).trans hd)
    _ ≤ 6 * (A * (36 * (R:ℝ)^2 * √(l:ℝ))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (shallow_layers e hr hl) hA) (by norm_num)
    _ = _ := by
      rw [← power_eq hr, Real.sqrt_div (Nat.cast_nonneg l)]
      unfold A power
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
