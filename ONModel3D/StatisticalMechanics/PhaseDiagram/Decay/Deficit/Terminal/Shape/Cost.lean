module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Width

/-! Cost above the fixed base of a mirror. A single term of the load suffices
when the exceptional count is at least a fixed fraction of the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset

variable {J : Type} [Fintype J] {s w A d : ℝ} {p : ℤ} {R r L m b l : ℕ}
    {T : Finset J} {x : J → ↥(slab s w R)}

theorem cost_from {y : J → ℕ} (hl : b+l ≤ R)
    (he : ∀ a ∈ T, b+l ≤ y a) :
    l*Shape.load A L #T ≤ Shape.costFrom A L R b y := by
  have h₁ : ∑ _i ∈ Ico b (b+l), Shape.load A L #T = l * Shape.load A L #T := by
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_cancel_left]
  rw [← h₁,Shape.costFrom]
  refine le_trans (sum_le_sum fun i hi => Shape.load_mono A L ?_)
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hl)
      (fun _ _ _ => Shape.load_nonneg _ _ _))
  exact card_le_card fun a ha =>
    mem_filter.mpr ⟨mem_univ _,(mem_Ico.mp hi).2.trans_le (he a ha)⟩

theorem cost_outer (h : Region s w A R r p) (ht : T.Nonempty) (hl : L ≤ #T)
    (hx : ∀ a ∈ T, (x a).val ∈ outer (slab s w R) A R r p) :
    (r:ℝ)^(2-A)*(#T:ℝ)^A ≤ Shape.costFrom A L R (Cap.base A R r p)
      (fun a => ((x a).val 0).toNat) / R := by
  have h₁ (a) (ha : a ∈ T) := height_far h (hx a ha)
  obtain ⟨a,ha⟩ := ht
  have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr ((by norm_num : 1 ≤ 16).trans h.radius)
  rw [le_div_iff₀ hR₀,mul_comm _ (R:ℝ),← mul_assoc,← length]
  exact (mul_le_mul (Nat.le_ceil _) (Shape.load_ge hl) (by positivity) (Nat.cast_nonneg _)).trans
    (cost_from ((h₁ a ha).1.trans (h₁ a ha).2) (fun _ h => (h₁ _ h).1))

theorem far_lower (hr : 1 ≤ r) (hA : 0 ≤ A) (hd : 0 ≤ d) (hm : d*r ≤ m) :
    d^A*(r:ℝ)^2 ≤ (r:ℝ)^(2-A)*(m:ℝ)^A := by
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hm hA) (by positivity : 0 ≤ (r:ℝ)^(2-A)))
  rw [Real.mul_rpow hd hr₀.le,mul_left_comm,← Real.rpow_add hr₀,sub_add_cancel,Real.rpow_two]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end
