module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap

/-! Bound a reading at one radius by its bounded tests there and an order 128 prediction on a larger wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)

open Detect.Displacement.Posterior (normMoment)
open Moment (low tail low_continuous low_depends tail_continuous tail_depends)

theorem norm_bound {d : ℝ} (hd : 0 < d) :
    ∃ b K : ℕ, ∃ M : ℝ, 2 ≤ b ∧ 16 ≤ K ∧ 0 < M ∧
      ∀ β ν, Row β ν → ∀ S l, Reader β S l → ∀ (r : ℕ) (n N : ℝ),
        b ≤ r → K*r ≤ S → 0 ≤ N → Tested l r n → Strong β 128 l (K*r) N →
        Strong β 128 l r (M*n+(d*(K:ℝ)^(-(95/32:ℝ)))*N) := by
  obtain ⟨b,K,C,hb,hK,hC,h⟩ := estimate (half_pos hd)
  let a := d/2 * (K:ℝ)^(-(95/32:ℝ))
  let T := max 1 (C/a)
  have hK₀ : 0 < K := by omega
  have ha : 0 < a := by unfold a; positivity
  have hT : 1 ≤ T := le_max_left ..
  have hT₀ := zero_lt_one.trans_le hT
  have h₁ : C ≤ a*T := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_max_right ..)
  refine ⟨b,K,T,hb,hK,zero_lt_one.trans_le hT,?_⟩
  intro β ν hν S l hl r n N hr hS hN ht hN' X hX hdX
  let Y := gibbsAverage β (box (r-1)) X
  let H := high β 128 X r
  let Z := tail (T*H) Y
  have hH : 0 ≤ H := high_nonneg ..
  have hy : Continuous Y := continuous_update _ hX
  have hy' : DependsOn Y (box r : Set Site) :=
    (Detect.wall_dependsOn (by omega : 0 < r) hX.measurable hdX).mono
      (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hz : Continuous Z := tail_continuous _ hy
  have hz' : DependsOn Z (box r : Set Site) := tail_depends _ hy'
  have hr' : r ≤ K*r := Nat.le_mul_of_pos_left _ hK₀
  have hm : normMoment β r 128 Y ≤ H^128 :=
    (high_pow β (by decide : 0 < 128) X r).symm.le
  obtain ⟨h₂,h₃⟩ := clip_prices (by decide : 1 ≤ 127) (by omega : 1 ≤ r) hy hH hT hm
  have hu : high β 128 Z (K*r) ≤ a*H+a*H := by
    refine (h β ν hν r hr Z hz hz').trans
      (add_le_add ?_ (mul_le_mul_of_nonneg_left h₃ ha.le))
    exact (mul_le_mul_of_nonneg_right h₁ (Detect.prediction_nonneg (β := β) Z r)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ ha.le)
  have hv := (hN' Z hz (hz'.mono (Finset.coe_subset.mpr (Cut.box_subset hr')))).trans
    (mul_le_mul_of_nonneg_left hu hN)
  have hw := test_bound hl ht (low_continuous (T*H) hy) (low_depends _ hy')
    (by positivity : 0 ≤ T*H) (fun σ => Moment.abs_clip (by positivity) _)
  have he : l Z + l (low (T*H) Y) = l X := by
    unfold Z tail
    rw [hl.sub hy (low_continuous _ hy),sub_add_cancel]
    exact hl.wall (by omega) hX
  rw [← he]
  exact ((abs_add_le _ _).trans (add_le_add hv hw)).trans_eq (by unfold a H; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate
