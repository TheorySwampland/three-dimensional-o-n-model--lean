module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Graph
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Weight

/-! A one-site change costs a bounded amount even with the additional field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open LeeYang (projection)
open FixedCenter.Large.Plane
open ExternalField.Decay (abs_coord_le)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

omit [Fintype V] in
theorem incident_bound (x : V) :
    ∑ e, (if A.u e = x ∨ A.v e = x then A.J e else 0) ≤ 6 * D := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_card_nsmul _ _ D fun e _ => A.strength e).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.degree x) A.nonneg

omit [DecidableEq V] in
theorem projection_change (i : Fin N) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (x : V) (σ τ : V → Spin N) (he : ∀ y, y ≠ x → σ y = τ y) :
    projection f i σ ≤ 2 + projection f i τ := by
  rw [← sub_le_iff_le_add, projection, projection, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single x]
  · have h := mul_le_mul_of_nonneg_left (abs_le.mp (abs_coord_le x i σ)).2 (hf x).1
    have g := mul_le_mul_of_nonneg_left (abs_le.mp (abs_coord_le x i τ)).1 (hf x).1
    linarith only [h, g, (hf x).2]
  · intro y _ hy
    rw [he y hy, sub_self]
  · simp

theorem background_change (x : V) (σ τ : V → Spin N) (he : ∀ y, y ≠ x → σ y = τ y) :
    potential A.w σ ≤ 2 + potential A.w τ := by
  rcases A.background with h | ⟨l, a, -, -, -, -, ha, ha', hw⟩
  · simp [h, potential]
  · have hp (η : V → Spin N) : potential A.w η = projection (fun _ => a) l η := by
      simp [hw, profile, potential, projection]
    rw [hp, hp]
    exact projection_change l (fun _ => ⟨ha, ha'⟩) x σ τ he

theorem action_change (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V) (σ τ : V → Spin N)
    (he : ∀ y, y ≠ x → σ y = τ y) :
    A.action f σ ≤ 2 * |6 * D| + 4 + A.action f τ := by
  rw [Frame.action, graph_energy, energy, energy]
  have hb := FixedCenter.Moderate.Coupling.exchange_update A.ferro (incident_bound A) σ τ x he
  linarith only [hb, projection_change A.i hf x σ τ he, background_change A x σ τ he]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
