module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Lock
import Mathlib.Tactic.Ring

/-! The oscillation of the exchange energy under a spin replacement,
ising-ii/center.md, lines 37–44, and os/vector/bridge.md, lines 40–48. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open scoped InnerProductSpace

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+}

def Bounded (u v : E → I) (J : E → ℝ) (B : ℝ) : Prop :=
  ∀ d : I → ℝ, (∀ i, 0 ≤ d i) →
    (∑ e, J e * (d (u e) + d (v e))) ≤ B * ∑ i, d i

variable {u v : E → I} {J : E → ℝ} {B : ℝ}

theorem Bounded.exchange_le (h : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e)
    (σ τ : I → Spin N) :
    |exchange u v J σ - exchange u v J τ| ≤ B * ∑ i, ‖(σ i).val - (τ i).val‖ := by
  rw [exchange, exchange, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (h (fun i => ‖(σ i).val - (τ i).val‖) (fun _ => norm_nonneg _)))
  intro e _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hJ e)]
  apply mul_le_mul_of_nonneg_left _ (hJ e)
  rw [← sub_add_sub_cancel _ ⟪(τ (u e)).val, (σ (v e)).val⟫_ℝ,
    ← inner_sub_left, ← inner_sub_right]
  refine (abs_add_le _ _).trans ?_
  simpa only [norm_eq_of_mem_sphere, one_mul, mul_one] using
    add_le_add (abs_real_inner_le_norm ((σ (u e)).val - (τ (u e)).val) (σ (v e)).val)
      (abs_real_inner_le_norm (τ (u e)).val ((σ (v e)).val - (τ (v e)).val))

theorem Bounded.exchange_one (h : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e) (hB : 0 ≤ B)
    {i : I} {σ τ : I → Spin N} (he : ∀ k, k ≠ i → σ k = τ k) :
    |exchange u v J σ - exchange u v J τ| ≤ 2 * B := by
  refine (h.exchange_le hJ σ τ).trans ?_
  rw [mul_comm 2, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun k _ hki => by rw [he k hki, sub_self, norm_zero])]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hB
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_add_one_eq_two]

theorem bounded_perm [AddCommGroup I] (p : Fin 3 → I) (β : ℝ) :
    Bounded (Prod.fst : I × Fin 3 → I) (fun e => e.1 + p e.2) (fun _ => β) (6*β) := by
  intro d _
  have h (j : Fin 3) : (∑ i, d (i + p j)) = ∑ i, d i :=
    Equiv.sum_comp (Equiv.addRight (p j)) d
  rw [Fintype.sum_prod_type_right]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
