module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Score

/-! A wide margin controls all translated centers and preserves the lower comparison at the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

variable {F : Site → ℕ → ℝ}

namespace Best

variable (h : Best F n T z R)
    (hh : 2 * (J:ℝ) * R < margin T z)

include hh in
theorem inside : J*R ≤ T := by
  unfold margin at hh
  have hx : 0 ≤ (J:ℝ) * R := by positivity
  exact_mod_cast (show (J:ℝ) * R ≤ T by linarith only [hh,hx,norm_nonneg z])

include hh in
theorem nearby (hx : x ∈ box (J*R)) :
    z+x ∈ box T ∧ 0 < margin T (z+x) ∧ margin T z ≤ 2*margin T (z+x) := by
  have hb := mem_box_norm.mp hx
  rw [Nat.cast_mul] at hb
  have h₁ := norm_add_le z x
  unfold margin at hh ⊢
  rw [mem_box_norm]
  exact ⟨by linarith only [h₁,hh,hb,norm_nonneg x],by linarith only [h₁,hh,hb,norm_nonneg x],
    by linarith only [h₁,hh,hb]⟩

include h

include hh in
theorem slope (hn : 0 < n) (hN : 0 ≤ F z R)
    (hx : x ∈ box (J*R)) (hl : n ≤ r) (hu : r ≤ J*R) :
    F (z+x) r ≤ F z R * (2 * ((r:ℝ)/R))^(95/32:ℝ) := by
  obtain ⟨hy,hp,hm⟩ := nearby hh hx
  exact h.compare hn hN hy hl (hu.trans (inside hh)) hp zero_le_two hm

theorem lower (hn : 0 < n) (hN : 0 ≤ F z R) (hk : 0 < k)
    (hl : n ≤ r) (hu : r ≤ T) (hr : r ≤ k*n) :
    F 0 r / (k:ℝ)^(95/32:ℝ) ≤ F z R := by
  have hT := hn.trans_le (hl.trans hu)
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hn.trans_le h.low)
  have ht : 0 < margin T 0 := by simp [margin,hT]
  have hm : margin T z ≤ 1*margin T 0 := by
    simp only [margin,norm_zero,sub_zero,one_mul]
    exact sub_le_self _ (norm_nonneg _)
  have he := h.compare hn hN (mem_box_norm.mpr (by rw [norm_zero]; positivity)) hl hu
    ht zero_le_one hm
  rw [one_mul] at he
  have hratio : (r:ℝ)/R ≤ k := (div_le_iff₀ hR).mpr (by
    exact_mod_cast hr.trans (Nat.mul_le_mul_left k h.low))
  exact (div_le_iff₀ (by positivity)).mpr (he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hratio (by norm_num : (0:ℝ) ≤ 95/32)) hN))

end Best

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
