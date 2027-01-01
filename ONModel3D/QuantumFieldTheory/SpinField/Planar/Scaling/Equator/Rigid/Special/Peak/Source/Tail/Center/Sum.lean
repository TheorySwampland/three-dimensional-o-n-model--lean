module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fractional last dyadic interval obeys the same bound as a whole
one. No monotonicity in the cutoff is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

def ratio : ℝ := (2:ℝ)^(-1/8:ℝ)

def total := 2 + (1-ratio)⁻¹

theorem ratio_mem : ratio ∈ Ioo (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos (by norm_num) _,rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩

theorem total_pos : 0 < total := by
  have hh := sub_pos.mpr ratio_mem.2
  unfold total
  positivity

theorem accumulate {f : ℝ → ℝ} {T D : ℝ} (ht : 1 ≤ T) (hD : 0 ≤ D)
    (hb : |f 1| ≤ D)
    (hs : ∀ k ∈ Icc (1:ℝ) T, ∀ w ∈ Icc k (2*k), w ≤ T →
      |f w-f k| ≤ D*k^(-1/8:ℝ)) :
    |f T| ≤ total*D := by
  have hh := sub_pos.mpr ratio_mem.2
  have h (n : ℕ) : ∀ t ∈ Icc (1:ℝ) T, t ≤ (2:ℝ)^n →
      |f t| ≤ (2+(1-ratio)⁻¹*(1-t^(-1/8:ℝ)))*D := by
    induction n with
    | zero =>
      intro t h₁ ht
      rw [pow_zero] at ht
      rw [le_antisymm ht h₁.1,one_rpow,sub_self,mul_zero,add_zero]
      linarith only [hD,hb]
    | succ n ih =>
      intro t h₁ h₂
      by_cases h₃ : t ≤ 2
      · have hk := hs 1 ⟨le_rfl,ht⟩ t ⟨h₁.1,by simpa using h₃⟩ h₁.2
        rw [one_rpow,mul_one] at hk
        have he := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos
          h₁.1 (by norm_num : (-1/8:ℝ) ≤ 0))
        linarith only [hk,hb,abs_sub_abs_le_abs_sub (f t) (f 1),
          mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) he) hD]
      have ht' : t/2 ∈ Icc (1:ℝ) T :=
        ⟨by linarith only [h₃],by linarith only [h₁.1,h₁.2]⟩
      rw [pow_succ] at h₂
      have hk := ih (t/2) ht' (by linarith only [h₂])
      have hj := hs (t/2) ht' t ⟨by linarith only [h₁.1],by linarith only⟩ h₁.2
      have heq : t^(-1/8:ℝ) = ratio*(t/2)^(-1/8:ℝ) := by
        rw [ratio,← mul_rpow (by norm_num) (zero_le_one.trans ht'.1),mul_div_cancel₀ _ two_ne_zero]
      rw [heq]
      refine ((sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hj)).trans
        (add_le_add le_rfl hk)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt T (show (1:ℝ) < 2 by norm_num)
  have hf := h n T ⟨ht,le_rfl⟩ hn.le
  unfold total
  linarith only [hf,mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le)
    (rpow_nonneg (zero_le_one.trans ht) (-1/8))) hD]

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
