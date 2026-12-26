module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Taylor
import Mathlib.Tactic

/-! First-order variation in time, including the change in evaluation point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Set

variable {b s Δ C ε K : ℝ}

theorem temporal_bound (hs : s ∈ slab b) (ht : s + Δ ∈ slab b) (hΔ : 0 ≤ Δ)
    {f : ℝ → ℝ} {d : ℝ} (hf : ∀ t ∈ slab b, DifferentiableAt ℝ f t)
    (hd : ∀ t ∈ Icc s (s + Δ), |deriv f t - d| ≤ C) :
    |f (s + Δ) - f s - Δ * d| ≤ C * Δ := by
  let g (t : ℝ) := f t - t * d
  have hg (t : ℝ) (hu : t ∈ Icc s (s + Δ)) :
      HasDerivAt g (deriv f t - d) t := by
    have h : t ∈ slab b := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    refine ((hf t h).hasDerivAt.sub ((hasDerivAt_id' t).mul_const d)).congr_deriv ?_
    rw [one_mul]
  have h₁ := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t hu => (hg t hu).hasDerivWithinAt) (C := C)
    (fun t hu => hd t (Ico_subset_Icc_self hu)) (s + Δ) ⟨le_add_of_nonneg_right hΔ,le_rfl⟩
  have h₂ : g (s + Δ) - g s = f (s + Δ) - f s - Δ * d := by unfold g; ring
  rw [Real.norm_eq_abs, h₂, add_sub_cancel_left] at h₁
  exact h₁

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Scalar ι} {V : Vector ι}
  (h : Control b f V C) (m : Modulus b f V ε K)
  (hs : s ∈ slab b) (ht : s + Δ ∈ slab b) (hΔ : 0 ≤ Δ) (x y : State ι)

include h hs ht hΔ

theorem temporal_field (i : ι) :
    |V (s + Δ) (x + y) i - V s (x + y) i| ≤ C * Δ := by
  have hh := temporal_bound (f := fun t => V t (x + y) i) (d := 0)
    hs ht hΔ (fun t h₁ => h.temporalField t h₁ _ _) (C := C) fun t h₁ => by
      rw [sub_zero]
      exact h.speed t ⟨hs.1.trans h₁.1, h₁.2.trans ht.2⟩ _ _
  simpa only [mul_zero, sub_zero] using hh

include m

theorem temporal_scalar :
    |f (s + Δ) (x + y) - f s (x + y) - Δ * dt f s x| ≤
      (ε + K * (Δ + ‖y‖)) * Δ := by
  refine temporal_bound (f := fun t => f t (x + y)) hs ht hΔ
    (fun t h₁ => h.temporal t h₁ _) ?_
  intro t h₁
  have h₂ : t ∈ slab b := ⟨hs.1.trans h₁.1,h₁.2.trans ht.2⟩
  refine (m.temporal _ _ hs h₂ x (x+y)).trans ?_
  rw [add_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr h₁.1)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (by linarith [h₁.2]) le_rfl) m.nonneg)

theorem field_remainder (i : ι) :
    |V (s + Δ) (x + y) i - V s x i - ∑ j, jac V s x i j * y j| ≤
      C * Δ + (Fintype.card ι : ℝ) * ((ε + K * ‖y‖) * ‖y‖) := by
  have he := first_order (h.field s hs i) x y m.nonneg (fun z j => m.first _ hs x z i j)
  have hh := temporal_field h hs ht hΔ x y i
  have h₁ : V (s + Δ) (x + y) i - V s x i - (∑ j, jac V s x i j * y j) =
      (V (s + Δ) (x + y) i - V s (x + y) i) +
      (V s (x + y) i - V s x i - (∑ j, jac V s x i j * y j)) := by ring
  rw [h₁]
  exact (abs_add_le _ _).trans (add_le_add hh he)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
