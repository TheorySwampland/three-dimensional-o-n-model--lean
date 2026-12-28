module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.PeakScale

/-! At an outer peak the small-radius price for the loss estimate
can be absorbed even with the quadratic expansion factor for the
inner window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical
open NonGaussian (betaChi)
open Weak.Lower (portion portion_pos)

theorem separation (L : ℕ) :
    ∃ B M : ℕ, Scale L B M ∧ ∀ β ∈ Set.Ioc 0 betaChi, ∀ i : ℕ, Weak.Peak β i →
      ∀ t : ℕ, 1 ≤ t → M*t ≤ 2^i →
        2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B / 8 * X β (2^i) := by
  obtain ⟨B,m,a⟩ := exists_scale L
  have hp := portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  let K := ((L:ℝ)+3)^2 * slidingConstant
  have hk := slidingConstant_pos
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (32*K / portion B)
  let M := max m n
  have he : m ≤ M := le_max_left ..
  have hb : Scale L B M :=
    ⟨a.six,a.paid,a.room.trans he,a.shift.trans he,a.close.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hp.le)⟩
  refine ⟨B,M,hb,fun β hβ i hi t ht hh => ?_⟩
  have ht' : t ≤ 2^i :=
    (Nat.le_mul_of_pos_left _ ((by decide : 0 < 6).trans_le (a.six.trans (a.room.trans he)))).trans hh
  have hu : 32*K ≤ portion B * M := by
    rw [mul_comm (portion B)]
    exact (div_le_iff₀ hp).mp (hn.le.trans (Nat.cast_le.mpr (le_max_right ..)))
  have hc : 32 * K * t ≤ portion B * (↑(2^i:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg t)).trans ?_
    rw [mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hp.le
  have hx := hi.regular hβ t ht ht'
  rw [Real.rpow_one] at hx
  rw [mul_assoc 2]
  refine (mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*K by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (positive hβ _).le
  rw [← mul_assoc,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
