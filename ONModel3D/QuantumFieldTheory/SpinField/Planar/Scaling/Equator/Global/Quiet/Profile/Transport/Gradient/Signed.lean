module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split a signed lattice probe into two nonnegative
ones before using the partition bound. This also handles
the parts of the derivative window with opposite signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian Filter MeasureTheory StatisticalMechanics Real Set Stress.Fixed
open Gap

variable {D : Finset Site} {a b : Site → ℝ} {r C B : ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}

theorem Exponential.sub (hx : Exponential D a ((2:ℝ) • X) r C)
    (hy : Exponential D a ((2:ℝ) • Y) r C)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    Exponential D a (X-Y) r (C+C) := by
  have hr := hx.range.1
  have h₁ := envelope_bounded hx.bounded r
  have h₂ := envelope_bounded hy.bounded r
  refine ⟨hx.range,hX.sub hY,(mean_mono D a (envelope_bounded (hX.sub hY) r)
    (h₁.add h₂) ?_).trans ?_⟩
  · intro σ
    simp only [envelope,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rcases le_total |Y σ| |X σ| with h | h
    · refine le_add_of_le_of_nonneg (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ (by positivity))) (exp_pos _).le
      linarith only [h,abs_sub (X σ) (Y σ)]
    refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    linarith only [h,abs_sub (X σ) (Y σ)]
  rw [mean_add D a h₁ h₂]
  exact add_le_add hx.bound hy.bound

theorem Local.signed (hl : Local ν s B C) (x : Site) (D : Finset Site)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ a)
    (h₁ : ∀ y ∈ move x (box (8*s)), a y ≤ B / Report.unit ν s)
    (h₂ : ∀ y ∉ move x (box s), b y = 0)
    (h₃ : ∀ y ∈ move x (box s), a y + 2/r * (2*|b y|) ≤ B / Report.unit ν s) :
    Exponential D a (probe D b) r (2*C+2*C) := by
  let p y := max (b y) 0
  let q y := max (-b y) 0
  have ht (w : Site → ℝ) (hw : 0 ≤ w) (hb : ∀ y, w y ≤ |b y|) :
      Exponential D a ((2:ℝ) • probe D w) r (2*C) := by
    have he : (2:ℝ) • probe D w = probe D ((2:ℝ) • w) := by
      funext σ
      simp only [probe,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [he]
    refine hl.exponential x D hr ha (smul_nonneg zero_le_two hw) h₁ ?_ ?_
    · intro y hy
      have hz := (hb y).trans_eq (by rw [h₂ _ hy,abs_zero])
      rw [Pi.smul_apply,le_antisymm hz (hw y),smul_zero]
    intro y hy
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb y) zero_le_two) (div_pos two_pos hr.1).le)).trans (h₃ y hy)
  have he : probe D b = probe D p - probe D q := by
    funext σ
    rw [probe,Pi.sub_apply,probe,probe,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_mul,show p y-q y = b y by
      unfold p q
      rcases le_total 0 (b y) with h|h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
      rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]]
  rw [he]
  exact (ht p (fun _ => le_max_right ..) (fun _ => max_le (le_abs_self _) (abs_nonneg _))).sub
    (ht q (fun _ => le_max_right ..) (fun _ => max_le (neg_le_abs _) (abs_nonneg _)))
    (probe_bounded ..) (probe_bounded ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
