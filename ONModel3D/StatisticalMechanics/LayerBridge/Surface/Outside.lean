module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Panel

/-! The three rows used by the loss belong to the slab, and replacing
the middle row leaves every other site fixed, os/vector/surface.md,
lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Prism
variable {N : ℕ+} {β : ℝ}

theorem Panel.loss_congr (P : Panel) (hβ : 0 ≤ β) {σ τ σ' τ' : SpinConfiguration N}
    (hσ : ∀ x ∈ P.slab, σ x = σ' x) (hτ : ∀ x ∈ P.slab, τ x = τ' x) :
    P.loss hβ σ τ = P.loss hβ σ' τ' := by
  have hl : level P.k P.base P.t ⊆ P.slab := by
    simpa only [Panel.slab, Nat.cast_zero, add_zero] using
      level_subset_column P.k P.base P.t (Nat.zero_le (2*P.r+2))
  have hr : level P.k P.base (P.t+(2*P.r:ℕ)+2) ⊆ P.slab := by
    simpa only [Panel.slab, Nat.cast_add, Nat.cast_ofNat, add_assoc] using
      level_subset_column P.k P.base P.t (le_refl (2*P.r+2))
  have he {u v : SpinConfiguration N} (hu : ∀ x ∈ P.slab, u x = v x)
      {t : ℤ} (ht : level P.k P.base t ⊆ P.slab) :
      rowAt P.k P.base t u = rowAt P.k P.base t v :=
    depends_rowAt _ _ _ fun x hx => hu x (ht hx)
  have hm : P.row σ = P.row σ' := he hσ (P.center_subset.trans P.interior_subset)
  rw [P.loss_eq, P.loss_eq, hm]
  simp only [Panel.density, he hσ hl, he hσ hr, he hτ hl, he hτ hr]

theorem Panel.fill_row (P : Panel) (σ τ : SpinConfiguration N) :
    fillRegion P.center σ (movePattern N (Pi.single P.k (P.t+1+P.r)) P.base (P.row τ)) =
      fun x => if x ∈ P.center then τ x else σ x := by
  let a : Site := Pi.single P.k (P.t+1+P.r)
  have he (x : ↥(move a P.base)) : movePattern N a P.base (P.row τ) x = τ x.val := by
    obtain ⟨i, rfl⟩ := (moveIndex a P.base).surjective x
    rw [movePattern_apply]
    exact congrArg τ (add_comm i.val a)
  change fillRegion (move a P.base) σ (movePattern N a P.base (P.row τ)) =
    fun x => if x ∈ move a P.base then τ x else σ x
  funext x
  by_cases hx : x ∈ move a P.base
  · rw [fillRegion, dite_eq_left hx, ite_eq_left hx]
    exact he ⟨x,hx⟩
  · simp [fillRegion, hx]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
