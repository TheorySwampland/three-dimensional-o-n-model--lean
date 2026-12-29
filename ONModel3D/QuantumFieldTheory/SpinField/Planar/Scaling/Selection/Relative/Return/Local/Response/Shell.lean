module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RareSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A geometric shell bound of order strictly above three is absolutely summable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Filter Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open StatisticalMechanics.PhaseDiagram.Scalar (exists_distance)
open scoped Classical

theorem shell_sum {b : ℕ} (hb : 1 < b) {γ : ℝ} (hγ : 3 < γ) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Site → ℝ} {A : ℝ}, 0 ≤ A → |f 0| ≤ A →
      (∀ (n : ℕ) (x : Site), (b : ℝ) ^ n ≤ ‖x‖ → ‖x‖ ≤ (b : ℝ) ^ (n + 1) →
        |f x| ≤ A * ((n : ℝ) + 1) ^ N * ((b : ℝ) ^ (-γ)) ^ n) →
      Summable f ∧ (∑' x, |f x|) ≤ C * A := by
  let ρ := (b : ℝ) ^ (3 - γ)
  let G (n : ℕ) := ((n : ℝ) + 1) ^ N * ρ ^ n
  let V := (3 * (b : ℝ)) ^ 3
  let C := 1 + V * ∑' n, G n
  have hb' : 1 < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have hb₀ := zero_lt_one.trans hb'
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hb₀ _
  have hρ₁ : ‖ρ‖ < 1 := by
    rw [Real.norm_of_nonneg hρ.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb' (sub_neg.mpr hγ)
  have hg (n : ℕ) : 0 ≤ G n := by dsimp [G]; positivity
  have hG : Summable G := by
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ N * ρ ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ N * ρ ^ n) 1).2
        (summable_pow_mul_geometric_of_norm_lt_one N hρ₁)
    refine (hs.mul_right ρ⁻¹).congr fun n => ?_
    simp only [G, Nat.cast_add, Nat.cast_one, pow_succ ρ, mul_assoc,
      mul_inv_cancel₀ hρ.ne', mul_one]
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 0 ≤ C := add_nonneg zero_le_one (mul_nonneg hV (tsum_nonneg hg))
  refine ⟨C, hC, fun {f A} hA h0 h => ?_⟩
  let X (n : ℕ) := ∑ x ∈ box (b ^ n - 1), |f x|
  have hX₀ : X 0 ≤ A := by
    have hbox : box 0 = {(0 : Site)} := by ext x; simp [mem_box_norm]
    simpa only [X, pow_zero, Nat.sub_self, hbox, sum_singleton] using h0
  have hρeq : (b : ℝ) ^ 3 * (b : ℝ) ^ (-γ) = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb₀]
    simp only [Nat.cast_ofNat, ρ, sub_eq_add_neg]
  have hcard (n : ℕ) :
      ((box (b ^ (n + 1) - 1)).card : ℝ) ≤ V * ((b : ℝ) ^ 3) ^ n := calc
    _ ≤ ((box (b ^ (n + 1))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (Cut.box_subset (Nat.sub_le _ _)))
    _ ≤ (3 * (b : ℝ) ^ (n + 1)) ^ 3 := by
      rw [box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ hb'.le (n := n + 1)]) 3
    _ = _ := by rw [pow_succ' (b : ℝ), ← mul_assoc, mul_pow, pow_right_comm ((b : ℝ)) n 3]
  have hstep (n : ℕ) : X (n + 1) - X n ≤ (V * A) * G n := by
    have hsub := Cut.box_subset (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ n)) 1)
    have he := sum_sdiff (f := fun x => |f x|) hsub
    change (∑ x ∈ box (b ^ (n + 1) - 1) \ box (b ^ n - 1), |f x|) + X n = X (n + 1) at he
    rw [← he, add_sub_cancel_right]
    let D := box (b ^ (n + 1) - 1) \ box (b ^ n - 1)
    let U := A * ((n : ℝ) + 1) ^ N * ((b : ℝ) ^ (-γ)) ^ n
    have hU : 0 ≤ U := by dsimp [U]; positivity
    calc
      _ ≤ (D.card : ℝ) * U := by
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul D _ U fun x hx => ?_
        obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
        obtain ⟨r, hr⟩ := exists_distance x
        rw [dist_zero_right] at hr
        have hlo : b ^ n ≤ r := by
          rw [mem_box_norm, hr, Nat.cast_le] at hx₂
          have hbn : 0 < b ^ n := Nat.pow_pos (by omega)
          omega
        have hlo' : (b : ℝ) ^ n ≤ ‖x‖ := by rw [hr, ← Nat.cast_pow]; exact_mod_cast hlo
        have hhi : ‖x‖ ≤ (b : ℝ) ^ (n + 1) := by
          rw [← Nat.cast_pow]
          exact (mem_box_norm.mp hx₁).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
        exact h n x hlo' hhi
      _ ≤ (V * ((b : ℝ) ^ 3) ^ n) * U :=
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (hcard n)) hU
      _ = _ := by
        dsimp only [G, U]
        rw [← hρeq, mul_pow]
        ring_nf
  have hpartial (S : Finset Site) : (∑ x ∈ S, |f x|) ≤ C * A := by
    obtain ⟨r, hr⟩ := (box_tendsto.eventually (eventually_ge_atTop S)).exists
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r hb
    have hin : S ⊆ box (b ^ n - 1) := hr.trans (Cut.box_subset (by omega))
    refine (sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => abs_nonneg _)).trans ?_
    have hsum := (sum_le_sum (s := range n) (fun j _ => hstep j)).trans
      ((hG.mul_left (V * A)).sum_le_tsum _ fun j _ => mul_nonneg (mul_nonneg hV hA) (hg j))
    rw [sum_range_sub, tsum_mul_left] at hsum
    change X n ≤ C * A
    have hh := (sub_le_iff_le_add.mp hsum).trans (add_le_add le_rfl hX₀)
    exact hh.trans_eq (by dsimp [C]; ring_nf)
  have hs := summable_of_sum_le (fun _ => abs_nonneg _) hpartial
  exact ⟨hs.of_abs, hs.tsum_le_of_sum_le hpartial⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
