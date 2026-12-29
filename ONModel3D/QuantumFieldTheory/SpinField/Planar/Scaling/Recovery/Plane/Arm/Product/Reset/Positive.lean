module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Basic

/-! A strictly positive reset vector has positive overlap with a nonzero nonnegative fiber. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory

theorem positive {X : Type*} [MeasurableSpace X] {μ : Measure X} {r k : X → ℝ}
    (hr : MemLp r 2 μ) (hk : MemLp k 2 μ) (hp : ∀ᵐ x ∂μ, 0 < r x)
    (hn : ∀ᵐ x ∂μ, 0 ≤ k x) (ha : 0 < ∫ x, (k x) ^ 2 ∂μ) :
    0 < ∫ x, r x * k x ∂μ := by
  have hi : Integrable (fun x => r x * k x) μ := hr.integrable_mul hk
  have hnn : ∀ᵐ x ∂μ, 0 ≤ r x * k x := by
    filter_upwards [hp, hn] with x hpx hnx using mul_nonneg hpx.le hnx
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp h0.symm
  have hsq : (fun x => (k x) ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hp, hz] with x hpx hzx
    change r x * k x = 0 at hzx
    have hkx := (mul_eq_zero.mp hzx).resolve_left hpx.ne'
    simp [hkx]
  exact ha.ne' (integral_eq_zero_of_ae hsq)

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem positive_fiber (ν : Measure C) (μ : Kernel C A) (η : Kernel C B)
    (r : C → A → ℝ) (k : C → A → B → ℝ)
    (hr : ∀ᵐ c ∂ν, MemLp (r c) 2 (μ c) ∧ ∀ᵐ a ∂μ c, 0 < r c a)
    (hk : ∀ᵐ c ∂ν, ∀ᵐ b ∂η c, MemLp (fun a => k c a b) 2 (μ c) ∧
      (∀ᵐ a ∂μ c, 0 ≤ k c a b) ∧ (∫ a, (k c a b) ^ 2 ∂μ c) = 1) :
    ∀ᵐ c ∂ν, ∀ᵐ b ∂η c, ∀ᵐ a ∂μ c, 0 < r c a * ∫ u, r c u * k c u b ∂μ c := by
  filter_upwards [hr, hk] with c ⟨hrc, hpc⟩ hkc
  filter_upwards [hkc] with b ⟨hkb, hnb, hab⟩
  have h := positive hrc hkb hpc hnb (hab.symm ▸ zero_lt_one)
  filter_upwards [hpc] with a ha using mul_pos ha h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
