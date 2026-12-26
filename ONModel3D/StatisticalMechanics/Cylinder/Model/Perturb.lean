module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Continuous
import Mathlib.Tactic.Ring

/-! A uniform comparison of two stabilizer tests goes through the
same bounded trace insertion on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

variable {A : Module.End ℂ (Carrier d)} {M δ η : ℝ} {z : ℂ} {f u : H N → ℂ}

theorem integrable_fixed (hR : IsType R) (A : Module.End ℂ (Carrier d))
    (hf : Continuous f) (p : GroupO N) :
    Integrable (fun h : H N => conj (LinearMap.trace ℂ _ (R (p * h.val) * A)) * f h)
      (haar (H N)) := by
  have ht := continuous_test hR A hf
  exact (ht.comp (continuous_const.prodMk continuous_id')).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem perturb (hR : IsType R) (hA : ∀ g, ‖LinearMap.trace ℂ _ (R g * A)‖ ≤ M)
    (hf : Continuous f) (hu : Continuous u) (p : GroupO N) (he : ∀ h, ‖f h - z * u h‖ ≤ η) :
    ‖K R p A f - z * K R p A u‖ ≤ M * η := by
  unfold K
  rw [← integral_const_mul, ← integral_sub (integrable_fixed hR A hf p)
    ((integrable_fixed hR A hu p).const_mul _)]
  refine (norm_integral_le_of_norm_le_const (C := M*η) (ae_of_all _ fun h => ?_)).trans_eq ?_
  · rw [mul_left_comm z, ← mul_sub, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hA _) (he h) (norm_nonneg _) ((norm_nonneg _).trans (hA 1))
  simp

theorem bridge (hR : IsType R) (hA : ∀ g, ‖LinearMap.trace ℂ _ (R g * A)‖ ≤ M)
    (hf : Continuous f) (hu : Continuous u) (p : GroupO N) (he : ∀ h, ‖f h - z * u h‖ ≤ η)
    (hz : ‖z‖ ≤ 1) (h₁ : ‖K R p 1 f - K R p A f‖ ≤ δ)
    (h₂ : ‖K R p 1 u - K R p A u‖ ≤ δ) :
    ‖K R p 1 f - z * K R p 1 u‖ ≤ 2 * δ + M * η := by
  have h₃ : ‖z * K R p A u - z * K R p 1 u‖ ≤ δ := by
    rw [← mul_sub, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h₂
  have h₄ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ (perturb hR hA hf hu p he))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₄ h₃).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
