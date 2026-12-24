module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Graphs divided into layers between two ends. Edges stay in a layer or join
neighbouring layers, with a bounded total coupling between two layers. The
layers can be counted from either end, and a linear profile over `k - 1` steps
costs at most the inverse of their number per unit area. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open LayerBridge.Capacity (cost)

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ} {ℓ : I → ℕ} {n : ℕ}
  {β A : ℝ}


/-- The layers `1, …, n` of a graph with couplings at most `β` per site and area `A`. -/
structure Layered (u v : E → I) (J : E → ℝ) (ℓ : I → ℕ) (n : ℕ) (β A : ℝ) : Prop where
  coupling : ∀ e, 0 ≤ J e
  strength : 0 ≤ β
  area : 0 ≤ A
  range : ∀ x, 1 ≤ ℓ x ∧ ℓ x ≤ n
  step : ∀ e, ℓ (u e) ≤ ℓ (v e) + 1 ∧ ℓ (v e) ≤ ℓ (u e) + 1
  degree : ∀ G : I → ℝ, (∀ x, 0 ≤ G x) →
    ∑ e, (if ℓ (u e) = ℓ (v e) then 0 else J e * (G (u e) + G (v e))) ≤ 2 * β * ∑ x, G x
  crossing : ∀ r, ∑ e, (if ℓ (u e) = ℓ (v e) then 0 else
    if min (ℓ (u e)) (ℓ (v e)) = r then J e else 0) ≤ β * A
  size : ∀ r, ((Finset.univ.filter fun x => ℓ x = r).card : ℝ) ≤ A

/-- Count the layers from the other end. -/
theorem Layered.reverse (h : Layered u v J ℓ n β A) :
    Layered u v J (fun x => n + 1 - ℓ x) n β A where
  coupling := h.coupling
  strength := h.strength
  area := h.area
  range x := by
    have := h.range x
    omega
  step e := by
    have h1 := h.range (u e)
    have h2 := h.range (v e)
    have h3 := h.step e
    omega
  degree G hG := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_) (h.degree G hG)
    have h1 := h.range (u e)
    have h2 := h.range (v e)
    simp only [show n + 1 - ℓ (u e) = n + 1 - ℓ (v e) ↔ ℓ (u e) = ℓ (v e) by omega]
  crossing r := by
    refine le_trans (Finset.sum_le_sum fun e _ => ?_) (h.crossing (n - r))
    have h1 := h.range (u e)
    have h2 := h.range (v e)
    have h3 := h.step e
    simp only [show n + 1 - ℓ (u e) = n + 1 - ℓ (v e) ↔ ℓ (u e) = ℓ (v e) by omega]
    split_ifs with h4 h5 h6 h6
    · exact le_rfl
    · exact le_rfl
    · exact absurd (by omega) h6
    · exact h.coupling e
    · exact le_rfl
  size r := by
    by_cases hr : r ≤ n + 1
    · refine le_of_eq_of_le ?_ (h.size (n + 1 - r))
      refine congrArg (fun S : Finset I => (S.card : ℝ)) (Finset.filter_congr fun x _ => ?_)
      have := h.range x
      omega
    · rw [Finset.filter_eq_empty_iff.mpr fun x _ => by omega, Finset.card_empty, Nat.cast_zero]
      exact h.area

/-- The total coupling across the first `k - 1` gaps between the layers. -/
theorem Layered.crossing_total (h : Layered u v J ℓ n β A) (k : ℕ) :
    ∑ e, (if ℓ (u e) = ℓ (v e) then 0 else if min (ℓ (u e)) (ℓ (v e)) < k then J e else 0) ≤
      (k - 1 : ℕ) * (β * A) := by
  have he (e : E) : (if ℓ (u e) = ℓ (v e) then 0 else
      if min (ℓ (u e)) (ℓ (v e)) < k then J e else 0) = ∑ r ∈ Finset.Ico 1 k,
        (if ℓ (u e) = ℓ (v e) then 0 else if min (ℓ (u e)) (ℓ (v e)) = r then J e else 0) := by
    have h1 := h.range (u e)
    have h2 := h.range (v e)
    by_cases h3 : ℓ (u e) = ℓ (v e)
    · simp [h3]
    · simp only [h3, ite_false]
      rw [Finset.sum_ite_eq]
      refine if_congr ?_ rfl rfl
      rw [Finset.mem_Ico]
      omega
  simp only [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun r _ => h.crossing r).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- The linear profile from one on the first layer to zero on the layer `k`. -/
def ramp (ℓ : I → ℕ) (k : ℕ) (x : I) : ℝ := ((k - ℓ x : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)

theorem Layered.ramp_cost (h : Layered u v J ℓ n β A) {k : ℕ} (hk : 2 ≤ k) :
    k * cost u v J (ramp ℓ k) ≤ 2 * (β * A) := by
  have hk1 : (0:ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : cost u v J (ramp ℓ k) ≤ ((k - 1 : ℕ) : ℝ)⁻¹^2 * ∑ e, (if ℓ (u e) = ℓ (v e) then 0 else
      if min (ℓ (u e)) (ℓ (v e)) < k then J e else 0) := by
    rw [cost, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h2 : ℓ (u e) = ℓ (v e)
    · simp [ramp, h2]
    · by_cases h3 : min (ℓ (u e)) (ℓ (v e)) < k
      · simp only [h2, h3, ite_true, ite_false, ramp]
        have h4 := h.step e
        have h5 : (((k - ℓ (u e) : ℕ) : ℝ) - ((k - ℓ (v e) : ℕ) : ℝ))^2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]
          have h6 : k - ℓ (u e) ≤ k - ℓ (v e) + 1 := by omega
          have h7 : k - ℓ (v e) ≤ k - ℓ (u e) + 1 := by omega
          have h6' : ((k - ℓ (u e) : ℕ) : ℝ) ≤ ((k - ℓ (v e) : ℕ) : ℝ) + 1 := by exact_mod_cast h6
          have h7' : ((k - ℓ (v e) : ℕ) : ℝ) ≤ ((k - ℓ (u e) : ℕ) : ℝ) + 1 := by exact_mod_cast h7
          constructor <;> linarith only [h6', h7']
        rw [← sub_div, div_eq_mul_inv, mul_pow, mul_comm (J e), mul_comm _ (((k - 1 : ℕ) : ℝ)⁻¹^2),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h.coupling e) h5) (sq_nonneg _)
      · have h4 : k - ℓ (u e) = 0 := by omega
        have h5 : k - ℓ (v e) = 0 := by omega
        simp [ramp, h2, h4, h5, show ¬(ℓ (u e) < k ∨ ℓ (v e) < k) by omega]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (h.crossing_total k) (sq_nonneg _))
  have hA : 0 ≤ β * A := mul_nonneg h.strength h.area
  have h3 : ((k - 1 : ℕ) : ℝ)⁻¹^2 * (((k - 1 : ℕ) : ℝ) * (β * A)) = β * A / ((k - 1 : ℕ) : ℝ) := by
    field_simp
  rw [h3] at h2
  have h4 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
  refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hk1]
  nlinarith only [mul_le_mul_of_nonneg_right h4 hA]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
