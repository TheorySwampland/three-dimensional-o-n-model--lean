module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Taper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous square norms on the two compact edges. The fourth
power of the taper compensates the cubic infrared estimate. At the
single pole in the upper edge, positive-energy decay forces zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real Set Filter
open scoped Topology ContDiff

def diameterNorm (F : ℝ → ℝ) (s c u : ℝ) :=
  (1-u^2)^8 * exp (mode F s (bottom c u))

def arcNorm (F : ℝ → ℝ) (s c r : ℝ) :=
  if r = c then 0 else (2 * height r)^8 * exp (mode F s (top c r))

variable {F : ℝ → ℝ} {c u r : ℝ}

@[simp] theorem diameter_center (F : ℝ → ℝ) (s c : ℝ) : diameterNorm F s c 0 = 1 := by
  simp [diameterNorm, mode]

theorem diameter_norm_pos (F : ℝ → ℝ) (s c : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < diameterNorm F s c u :=
  mul_pos (pow_pos (diameter_pos hu) _) (exp_pos _)

theorem arc_norm_pos (F : ℝ → ℝ) (s : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (hne : r ≠ c) :
    0 < arcNorm F s c r := by
  rw [arcNorm, ite_eq_right hne]
  exact mul_pos (pow_pos (mul_pos two_pos (height_pos hr)) _) (exp_pos _)

theorem diameter_log (F : ℝ → ℝ) (s c : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    log (diameterNorm F s c u) = 8 * log (1-u^2) + mode F s (bottom c u) := by
  rw [diameterNorm, log_mul (pow_ne_zero _ (diameter_pos hu).ne') (exp_pos _).ne',
    log_pow, log_exp]
  norm_num

theorem arc_log (F : ℝ → ℝ) (s : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (hne : r ≠ c) :
    log (arcNorm F s c r) = 8 * taperArc r + upperMode F s c r := by
  rw [arcNorm, ite_eq_right hne, log_mul (pow_ne_zero _ (mul_pos two_pos (height_pos hr)).ne')
    (exp_pos _).ne', log_pow, log_exp, taperArc, upperMode]
  norm_num

private theorem vanishing {f g : ℝ → ℝ} {x : ℝ} {A : Set ℝ}
    (hg : Continuous g) (hf : ∀ t ∈ A, 0 ≤ f t) (h : ∀ t ∈ A, f t ≤ g t)
    (hx : f x = 0) (hy : g x = 0) : ContinuousWithinAt f A x := by
  rw [ContinuousWithinAt, hx]
  have ht : Tendsto g (𝓝[A] x) (𝓝 0) := hy ▸ hg.continuousWithinAt.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (eventually_mem_nhdsWithin.mono hf) (eventually_mem_nhdsWithin.mono h)

private theorem diameter_growth (h : Density F) (hc : c ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (-1 : ℝ) 1, diameterNorm F s c u ≤
      C * ((1-u^2)^6 * chord c u ^ 2 + (1-u^2)^2 * chord c u ^ 6) := by
  obtain ⟨C, hC, hb⟩ := h.mode_bound s
  refine ⟨C, hC, fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with he | h₁
  · simp [← he, diameterNorm]
  rcases hu.2.eq_or_lt with he | h₂
  · simp [he, diameterNorm]
  have hd := diameter_pos ⟨h₁, h₂⟩
  have hv := chord_pos hc u
  have he : exp (-bottom c u) = (chord c u / (1-u^2))^2 := by
    rw [bottom, show -(2 * (log (1-u^2)-log (chord c u))) =
      2 * (log (chord c u) - log (1-u^2)) by ring, ← log_div hv.ne' hd.ne',
      ← Nat.cast_two, ← log_pow, exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hb (bottom c u)) (by positivity : 0 ≤ (1-u^2)^8)).trans_eq ?_
  rw [he]
  field_simp

private theorem arc_growth (h : Density F) (c s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0 : ℝ) 1, arcNorm F s c r ≤
      C * ((r*(1-r))^3 * (c-r)^2 + r*(1-r) * (c-r)^6) := by
  obtain ⟨C, hC, hb⟩ := h.mode_bound s
  refine ⟨4^8*C, by positivity, fun r hr => ?_⟩
  have h₀ := hr.1
  have h₁ := sub_nonneg.mpr hr.2
  by_cases hn : r = c
  · rw [arcNorm, ite_eq_left hn]
    positivity
  rw [arcNorm, ite_eq_right hn]
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, height]
  rcases hr.2.eq_or_lt with he | hq
  · simp [he, height]
  have hd : 0 < r * (1-r) := mul_pos hp (sub_pos.mpr hq)
  have ht := sub_ne_zero.mpr (Ne.symm hn)
  have hv : exp (-top c r) = (c-r)^2 / (r*(1-r)) := by
    rw [top_log ⟨hp, hq⟩ (Ne.symm hn), mul_comm (1-r), Real.exp_neg,
      exp_log (div_pos hd (sq_pos_of_ne_zero ht)), inv_div]
  refine (mul_le_mul_of_nonneg_left (hb (top c r))
    (by positivity : 0 ≤ (2 * height r)^8)).trans_eq ?_
  rw [hv, height, ← mul_assoc (2 : ℝ) 2, show ((2 : ℝ) * 2) = 4 by norm_num,
    show (4 * Real.sqrt (r * (1-r))) ^ 8 = 4^8 * (r * (1-r))^4 by
      rw [mul_pow]
      congr 1
      rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt hd.le]]
  field_simp

theorem diameter_norm_continuous (h : Density F) (hc : c ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ContinuousOn (diameterNorm F s c) (Icc (-1 : ℝ) 1) := by
  intro u hu
  by_cases hn : u ∈ Ioo (-1 : ℝ) 1
  · have hf := h.diff.continuous
    have hb := (bottom_smooth hc hn).continuousAt
    unfold diameterNorm mode
    exact (show ContinuousAt (fun x => (1-x^2)^8 * exp
      (F (s + bottom c x) - F s - 3 * bottom c x)) u by fun_prop).continuousWithinAt
  obtain ⟨C, _, hh⟩ := diameter_growth h hc s
  have he : u = -1 ∨ u = 1 := by
    simp only [mem_Ioo, not_and_or, not_lt] at hn
    rcases hn with h₁ | h₂
    · exact Or.inl (le_antisymm h₁ hu.1)
    exact Or.inr (le_antisymm hu.2 h₂)
  refine vanishing (by unfold chord; fun_prop) (fun _ _ => by unfold diameterNorm; positivity)
    hh ?_ ?_ <;> rcases he with rfl | rfl <;> norm_num [diameterNorm]

theorem arc_norm_continuous (h : Density F) (c s : ℝ) :
    ContinuousOn (arcNorm F s c) (Icc (0 : ℝ) 1) := by
  intro r hr
  by_cases hn : r ∈ Ioo (0 : ℝ) 1 ∧ r ≠ c
  · have hf := h.diff.continuous
    have hh := continuous_height
    have hp := hn.1.1
    have hq := sub_pos.mpr hn.1.2
    have hne := sub_ne_zero.mpr hn.2.symm
    have hx : arcNorm F s c =ᶠ[𝓝 r] fun t => (2 * height t)^8 * exp (mode F s (top c t)) :=
      (isOpen_ne.eventually_mem hn.2).mono fun _ ht => ite_eq_right ht
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.congr ?_ hx.symm
    simp only [mode, top_split]
    fun_prop (disch := first | assumption | positivity)
  obtain ⟨C, _, hh⟩ := arc_growth h c s
  have he : r = 0 ∨ r = 1 ∨ r = c := by
    simp only [mem_Icc] at hr
    simp only [mem_Ioo] at hn
    grind
  refine vanishing (by fun_prop) (fun x _ => by unfold arcNorm; split <;> positivity) hh ?_ ?_ <;>
    rcases he with rfl | rfl | rfl <;> simp [arcNorm, height]

theorem diameter_norm_smooth (h : ContDiff ℝ 2 F) (hc : c ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ContDiffAt ℝ 2 (diameterNorm F s c) 0 := by
  have hb := (bottom_smooth hc (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  unfold diameterNorm mode
  fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
