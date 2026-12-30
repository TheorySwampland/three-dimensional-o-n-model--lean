module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Weighted
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalization of an arbitrary second moment test and the direct
energy estimate when its support is comparable to the full panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Meet.Reading (record)
open Meet.Taylor (table)
open Real (conjExponent)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {N s r : ℕ} {f : Test A N} {c d D : ℝ}

theorem unit_moment (hp : ∀ S x, 0 < entries p S x) (hf : normAt p 2 f ≤ 1) :
    mixtureMoment (record p p (box N)) (conjExponent ((2:ℕ):ℝ)) f ≤ 1 := by
  have h₁ : conjExponent ((2:ℕ):ℝ) = ((2:ℕ):ℝ) := by norm_num [Real.conjExponent]
  rw [h₁]
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (normAt_nonneg _ _ _) hf 2).trans_eq (one_pow _))
  rw [normAt_power hp two_pos]
  change (∑ y : Word A N, (entries p (box N) y + entries p (box N) y)/2 *
    |f y| ^ ((2:ℕ):ℝ)) = ∑ y, entries p (box N) y * |f y|^2
  refine sum_congr rfl fun y _ => ?_
  rw [Real.rpow_natCast]
  ring

theorem test_unit (hp : ∀ S x, 0 < entries p S x) (F : Row A N)
    (hF : ∀ g : Test A N, normAt p 2 g ≤ 1 → |F g| ≤ c) (f : Test A N) :
    |F f| ≤ c*normAt p 2 f := by
  rcases (normAt_nonneg p 2 f).eq_or_lt with h|h
  · rw [normAt_two] at h
    have he := norm_eq_zero.mp h.symm
    have hz : f = 0 := by
      funext x
      have h₁ := (Hilbert.sample p hp).average_expand (show box N ⊆ box N from le_rfl) f x
      rw [he,map_zero] at h₁
      exact h₁.symm
    rw [hz,map_zero,abs_zero,normAt_two,← Meet.Correction.expand_apply,map_zero,norm_zero,mul_zero]
  have h₁ : normAt p 2 ((normAt p 2 f)⁻¹ • f) ≤ 1 := by
    rw [normAt_two,← Meet.Correction.expand_apply,map_smul,norm_smul_of_nonneg (inv_nonneg.mpr h.le),
      Meet.Correction.expand_apply,← normAt_two,inv_mul_cancel₀ h.ne']
  have h₂ := hF _ h₁
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h] at h₂
  rwa [mul_comm c]

theorem energy_second (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (hd : 0 < d) (hD : 0 < D) {w : ∀ r, Word A r → ℝ} (hw : Decays p 4 d D w) (n : ℕ) :
    Meet.Mixing.second p (box n) (energy w n) ≤ 8*D*(1+n)^3 := by
  obtain ⟨_,_,h⟩ := layer_budget hd
  have h₁ := (h hh (k := 2) le_rfl hD (hw.mono (by decide) le_rfl le_rfl) (Nat.zero_le n)).1
  rw [Meet.Fisher.expand_second hp,← normAt_two,normAt,expand_energy hh]
  exact h₁

theorem large_pairing {K : Channel (width r) A} (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p) (hd : 0 < d) (hD : 0 < D)
    {w : ∀ r, Word A r → ℝ} (hw : Decays p 4 d D w) (h : N ≤ s) (hn : s < 2*N) (f : Test A N) :
    |pairing hc hp s (lift h f) (energy w (Tree.combine s r))| ≤
      (16*(2*(width r:ℝ))^3)*D*(1+N)^4*normAt p 2 f := by
  have h₁ := Feedback.pairing_norm hc hp s (lift h f) (energy w (Tree.combine s r))
  rw [← normAt_two,normAt_lift] at h₁
  have h₂ : 1+((Tree.combine s r:ℕ):ℝ) ≤ (2*(width r:ℝ))*(1+N) := by
    have h₃ : (s:ℝ)*width r ≤ (2*N:ℝ)*width r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (Nat.cast_nonneg _)
    have h₄ : 1+(r:ℝ) ≤ width r := by
      exact_mod_cast (show 1+r ≤ width r by unfold width; omega)
    rw [Tree.combine,Nat.cast_add,Nat.cast_mul]
    linarith only [h₃,h₄,Nat.cast_nonneg (α := ℝ) (width r)]
  have h₃ := energy_second hp hh hd hD hw (Tree.combine s r)
  have h₄ := normAt_nonneg p 2 f
  refine h₁.trans ((mul_le_mul_of_nonneg_left (h₃.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity)))
      (by positivity)).trans ?_)
  rw [mul_pow]
  calc
    _ = 16*(2*(width r:ℝ))^3*D*(1+N)^3*normAt p 2 f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by decide))
      (by positivity)) h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
