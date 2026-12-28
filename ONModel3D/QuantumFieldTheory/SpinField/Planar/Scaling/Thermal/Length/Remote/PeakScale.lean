module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower

/-! A fixed separation factor for selecting remote labels on
a peak. No intermediate radius between the two scales is assumed
to satisfy a regularity condition. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open NonGaussian (betaChi)
open Weak.Lower

variable {β : ℝ} {i s t B L M : ℕ} {z : Site} {D : Finset Site}

structure Scale (L B M : ℕ) : Prop where
  six : 6 ≤ B
  paid : 54 * slidingConstant * expense ≤ B
  room : B ≤ M
  shift : L+3 ≤ M
  close : 32 * ((L:ℝ)+3) ≤ portion B * M

theorem exists_scale (L : ℕ) : ∃ B M : ℕ, Scale L B M := by
  obtain ⟨B,hB,hc⟩ := exists_ratio
  have hp := portion_pos (show 1 ≤ B by omega)
  obtain ⟨k,hk⟩ := exists_nat_gt (32 * ((L:ℝ)+3) / portion B)
  refine ⟨B,max (max B (L+3)) k,hB,hc,by omega,by omega,?_⟩
  rw [mul_comm (portion B)]
  exact (div_le_iff₀ hp).mp (hk.le.trans (Nat.cast_le.mpr (le_max_right ..)))


theorem Scale.interior (a : Scale L B M) (hst : M*t ≤ s)
    (hz : z ∈ box (2*s)) {x : Site} (hx : x-z ∈ box (3*t)) :
    ‖x‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ) := by
  have h₁ : 6*t ≤ s := (Nat.mul_le_mul_right t (a.six.trans a.room)).trans hst
  have h₂ : 6*(s/B) ≤ s := (Nat.mul_le_mul_right _ a.six).trans (Nat.mul_div_le s B)
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (show 3*t+2*s+s/B ≤ 3*s by omega)
  have hu := mem_box_norm.mp hx
  have hv := mem_box_norm.mp hz
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₃ hu hv
  exact (add_le_add ((norm_le_norm_sub_add x z).trans (add_le_add hu hv)) le_rfl).trans h₃

theorem Scale.near (a : Scale L B M) (hb : β ∈ Set.Ioc 0 betaChi) (hi : Weak.Peak β i)
    (ht : 1 ≤ t) (hst : M*t ≤ 2^i) :
    2 * X β ((L+3)*t) ≤ portion B / 8 * X β (2^i) := by
  have hu : (L+3)*t ≤ 2^i := (Nat.mul_le_mul_right t a.shift).trans hst
  have hx := hi.regular hb ((L+3)*t) ( one_le_mul_of_one_le_of_one_le (by omega) ht) hu
  rw [Real.rpow_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  have hp := portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  have hc : 32 * ((L:ℝ)+3) * t ≤ portion B * (↑(2^i:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_right a.close (Nat.cast_nonneg t)).trans ?_
    rw [mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hst) hp.le
  refine (mul_le_mul_of_nonneg_left hx zero_le_two).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (positive hb _).le
  rw [← mul_assoc,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
