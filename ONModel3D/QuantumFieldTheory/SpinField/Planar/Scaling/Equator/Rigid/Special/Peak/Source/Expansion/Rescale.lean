module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reparametrizing the aperture absorbs the larger loss at
the separating wall. The derivative retains half of the gain
over the fifth inverse power of the separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter Real Set
open scoped Topology

def power (κ : ℝ) := (5+κ)/κ

theorem power_ge {κ : ℝ} (hκ : 0 < κ) : 1 ≤ power κ := by
  rw [power,le_div_iff₀ hκ]
  linarith

structure Accurate (κ l b K : ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) : Prop where
  top : Series (K*l^(-(14:ℝ))) f
  approx : ∀ r ∈ Icc l b, Series (K*r^(-(14:ℝ))) (g r)
  error : ∀ r ∈ Icc l b, ∀ t : ℝ, |t|≤1/2 → |g r t-f t| ≤ K*b^(-(10:ℝ))*r^κ
  size : ∀ t : ℝ, |t|≤1/2 → |f t| ≤ K*b^(-5+κ)

theorem rescale {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ≥ (1:ℝ), ∀ {l b K : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ},
      0 < l → l ≤ b^(power κ) → b ∈ Ioc (0:ℝ) 1 → 1 ≤ K → Accurate κ l b K f g →
      Taylor (C*K*b^(-5+κ/2)) f := by
  have hp := zero_lt_one.trans_le (power_ge hκ)
  obtain ⟨C,hC,h⟩ := dyadic hκ (by positivity : 0 < power κ * 14)
  refine ⟨C,hC,?_⟩
  intro l b K f g hl hb hv hK ha
  let u := l^(power κ)⁻¹
  have hu : 0 < u := rpow_pos_of_pos hl _
  have he : u^(power κ) = l := by
    unfold u
    rw [← rpow_mul hl.le,inv_mul_cancel₀ hp.ne',rpow_one]
  have hu' : u ≤ b := le_of_not_gt fun hh =>
    hb.not_gt ((rpow_lt_rpow hv.1.le hh hp).trans_eq he)
  have hw := one_le_rpow_of_pos_of_le_one_of_nonpos hv.1 hv.2
    (by norm_num : -(5:ℝ) ≤ 0)
  have hk := one_le_mul_of_one_le_of_one_le hK hw
  have hy (r) (hr : r ∈ Icc u b) : r^(power κ) ∈ Icc l b :=
    ⟨he.symm.le.trans (rpow_le_rpow hu.le hr.1 hp.le),
      (rpow_le_rpow_of_exponent_ge (hu.trans_le hr.1) (hr.2.trans hv.2) (power_ge hκ)).trans
        ((rpow_one r).le.trans hr.2)⟩
  have hz (r) (hr : 0 < r) : K*(r^(power κ))^(-(14:ℝ)) ≤ K*b^(-(5:ℝ))*r^(-(power κ * 14)) := by
    rw [← rpow_mul hr.le,mul_neg]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hK) hw)
      (rpow_pos_of_pos hr _).le
  have hs : ∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ K*b^(-(5:ℝ))*b^κ := fun t ht =>
    (ha.size t ht).trans_eq (by rw [mul_assoc,← rpow_add hv.1])
  have hh := hz u hu
  rw [he] at hh
  have hc := h (f := f) (g := fun r => g (r^(power κ))) hu hu' hv.2 hk
    (fun r hr => (ha.approx _ (hy r hr)).mono (hz _ (hu.trans_le hr.1))) (ha.top.mono hh)
  have h₁ : ∀ r ∈ Icc u b, ∀ t : ℝ, |t| ≤ 1/2 →
      |g (r^(power κ)) t-f t| ≤ K*b^(-(5:ℝ))*r^κ := by
    intro r hr t hm
    have hr' := hu.trans_le hr.1
    refine (ha.error _ (hy r hr) t hm).trans ?_
    rw [← rpow_mul hr'.le,show power κ * κ = 5+κ by rw [power,div_mul_cancel₀ _ hκ.ne'],
      rpow_add hr',← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hr' _).le
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hr'.le hr.2 (by norm_num : (0:ℝ) ≤ 5))
      (mul_nonneg (zero_le_one.trans hK) (rpow_pos_of_pos hv.1 _).le)).trans_eq ?_
    rw [mul_assoc,← rpow_add hv.1]
    norm_num
  have h₂ := hc h₁ hs
  rw [show C*K*b^(-5+κ/2) = C*(K*b^(-(5:ℝ)))*b^(κ/2) by rw [rpow_add hv.1]; ring]
  exact ⟨ha.top.differentiableAt,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
