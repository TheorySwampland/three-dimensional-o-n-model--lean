module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Conditional

/-! Conditional deviations from the applied field for the original and
pinned exchange potentials, ising-ii/center.md, lines 37–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+}
    {u v : E → I} {J : E → ℝ} {B M : ℝ} {U : (I → Spin N) → ℝ} {S : Finset I} {f : I → ℝ}

private theorem remove_field (j : Fin N) (ho : Outside S U) (hf : ∀ i ∈ S, f i = M)
    {i : I} (hi : i ∈ S) {σ τ : I → Spin N} (he : ∀ k, k ≠ i → σ k = τ k) (A D : ℝ) :
    (A + U σ + projection f j σ - M * (σ i).val j) -
      (D + U τ + projection f j τ - M * (τ i).val j) = A - D := by
  have hU := ho σ τ fun k hk => he k (fun h => hk (h.symm ▸ hi))
  have hp : projection f j σ - M * (σ i).val j = projection f j τ - M * (τ i).val j := by
    unfold projection
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun k => f k * (τ k).val j) (Finset.mem_univ i),
      hf i hi, add_sub_cancel_right, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun k hk => by rw [he k (Finset.mem_erase.mp hk).1]
  rw [hU, add_sub_assoc, add_sub_assoc (D + U τ), hp, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]

theorem Bounded.local_deviation (h : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e) (hB : 0 ≤ B)
    (j : Fin N) (hU : Continuous U) (ho : Outside S U) (hf : ∀ i ∈ S, f i = M)
    {i : I} (hi : i ∈ S) :
    mean (potential u v J j f U) (fun σ => deviation j (σ i)) ≤ Real.exp (2*B) * lock j M := by
  refine mean_deviation (continuous_potential u v J j f hU) i j M (2*B) fun σ τ he => ?_
  rw [potential, potential, remove_field j ho hf hi he]
  exact h.exchange_one hJ hB he

theorem Bounded.pinned_deviation (h : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e) (hB : 0 ≤ B)
    (j : Fin N) (hU : Continuous U) (ho : Outside S U) (hf : ∀ i ∈ S, f i = M)
    {i : I} (hi : i ∈ S) :
    mean (pinned u v J S j f U) (fun σ => deviation j (σ i)) ≤ Real.exp (2*B) * lock j M := by
  refine mean_deviation (continuous_pinned u v J S j f hU) i j M (2*B) fun σ τ he => ?_
  rw [pinned, pinned, remove_field j ho hf hi he]
  exact h.exchange_one hJ hB (i := i) fun k hk => by rw [pin, pin, he k hk]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
