module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free

/-! A uniform finite-volume price bound and superlinear ordinary
history give strict growth above three halves on every pair of
critical radii, under the low-deficit interval estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open NonGaussian StatisticalMechanics
open Scaling.Thermal.Length (X)
open IntegerCharge.Growth.History (State)

variable {l : ℕ} {K α H : ℝ}

theorem of_price (hl : 4 ≤ l) (hp : ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ K)
    (hα : 0 < α) (hH : 0 < H)
    (hu : ∀ s : ℕ, 1 ≤ s → Charge.Regular (X betaChi) (1+α) H s) (hq : Quiet) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ ∀ s : ℕ, Charge.Regular (X betaChi) (3/2+η) C s := by
  obtain ⟨K',hK',hr⟩ := Free.roots hl hp
  exact of_superlinear hl hK'.le hr hα hH hu hq

theorem power (hl : 4 ≤ l) (hp : ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ K)
    (hα : 0 < α) (hH : 0 < H)
    (hu : ∀ s : ℕ, 1 ≤ s → Charge.Regular (X betaChi) (1+α) H s) (hq : Quiet) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ ν : State, IsFreeBoundaryState betaChi ν →
      ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        c * ((R:ℝ)/r) ^ (3/2+η) * boxSum ν r ≤ boxSum ν R := by
  obtain ⟨η,C,hη,hC,h⟩ := of_price hl hp hα hH hu hq
  have hC' := zero_lt_one.trans_le hC
  refine ⟨η,C⁻¹,hη,inv_pos.mpr hC',fun ν hν r R hr hR => ?_⟩
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have ht := h R r hr hR
  rw [show (r:ℝ)/R = ((R:ℝ)/r)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity), mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at ht
  rw [mul_assoc, inv_mul_le_iff₀ hC', mul_comm (((R:ℝ)/r)^(3/2+η))]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
