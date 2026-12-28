module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the last smoothing scale inside the collar and move
the high moments to a single reference amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory Plan.Scale
open NonGaussian.Qualification (amplitude amplitude_pos)

variable {ν : State} {α C A : ℝ}

theorem dyadic_radius {b d : ℕ} (hb : 1 ≤ b) (hd : 2*b ≤ d) :
    ∃ m : ℕ, 2*(b*2^m) ≤ d ∧ (d:ℝ) ≤ 4*(b:ℝ)*2^m := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hq : 0 < 2*(b:ℝ) := by positivity
  obtain ⟨m,h,k⟩ := exists_nat_pow_near
    ((one_le_div hq).mpr (show 2*(b:ℝ) ≤ d by exact_mod_cast hd)) (one_lt_two (α := ℝ))
  refine ⟨m,?_,?_⟩
  · have hu : 2*((b:ℝ)*2^m) ≤ d := (by ring : 2*((b:ℝ)*2^m) = 2^m * (2*b)).trans_le
      ((le_div_iff₀ hq).mp h)
    exact_mod_cast hu
  rw [pow_succ] at k
  exact ((div_lt_iff₀ hq).mp k).le.trans_eq (by ring)

theorem compare (a : Growth ν α C) {s t d : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≤ 2*t) (hd : t ≤ d) :
    amplitude ν t ≤ 4*C * amplitude ν d * ((d:ℝ)/s)^2 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h₁ := (one_le_div ht').mpr (Nat.cast_le.mpr hd)
  have h₂ : (d:ℝ)/t ≤ 2*((d:ℝ)/s) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht' hs']
    exact (mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ 2*t by exact_mod_cast hst)
      (Nat.cast_nonneg d)).trans_eq (by ring)
  have ha := amplitude_pos a.free d
  have hu := Real.rpow_le_rpow_of_exponent_le h₁
    (show (3:ℝ)/2-α ≤ (2:ℕ) by push_cast; linarith [a.pos])
  rw [Real.rpow_natCast] at hu
  rw [mul_right_comm (4*C)]
  apply (div_le_iff₀ ha).mp
  refine (a.harmonic t d ht hd).trans ?_
  exact (mul_le_mul_of_nonneg_left (hu.trans (pow_le_pow_left₀
    (zero_le_one.trans h₁) h₂ _)) a.constant_pos.le).trans_eq (by ring)

theorem amplitude_bound_of_le (a : Growth ν α C) (b : ℕ) (hb : 1 ≤ b) {p : ℕ}
    {M : ℝ} (hM : 0 ≤ M) (ha : 0 < A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {s r d : ℕ} {Y : Ω → ℝ}, 1 ≤ s → 1 ≤ r → 128*r ≤ d →
      2*(b*s) ≤ d → (∀ x, 0 ≤ Y x) → (∀ x, Y x ≤ M) →
      (2*r ≤ b*s → (∫ x, Y x^p ∂μ) ≤ (A*amplitude ν (b*s)/amplitude ν r)^p) →
      (∫ x, Y x^p ∂μ) ≤ (L * (amplitude ν d / amplitude ν r) * ((d:ℝ)/s)^2)^p := by
  refine ⟨max (max 1 M) A * (4*C), one_le_mul_of_one_le_of_one_le
    ((le_max_left 1 M).trans (le_max_left ..))
    (one_le_mul_of_one_le_of_one_le (by norm_num) a.constant), ?_⟩
  intro Ω _ μ _ s r d Y hs hr hdr hd hy hy' h
  have hr' := amplitude_pos a.free r
  have hs' : s ≤ b*s := Nat.le_mul_of_pos_left _ hb
  have bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ max (max 1 M) A)
      (t : ℕ) (ht : 1 ≤ t) (hst : s ≤ 2*t) (htd : t ≤ d) :
      (x * amplitude ν t / amplitude ν r)^p ≤
        (max (max 1 M) A * (4*C) * (amplitude ν d / amplitude ν r) * ((d:ℝ)/s)^2)^p := by
    have ht' := amplitude_pos a.free t
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact (div_le_div_of_nonneg_right (mul_le_mul hx' (compare a hs ht hst htd)
      ht'.le (hx.trans hx')) hr'.le).trans_eq (by ring)
  by_cases he : 2*r ≤ b*s
  · exact (h he).trans (bound A ha.le (le_max_right ..) (b*s) (hs.trans hs') (by omega)
      (by omega))
  have h₀ : (∫ x, Y x^p ∂μ) ≤ M^p := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (hy x) p)
      (integrable_const (M^p)) (ae_of_all _ fun x =>
        pow_le_pow_left₀ (hy x) (hy' x) p)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  have h₁ := bound M hM ((le_max_right 1 M).trans (le_max_left ..)) r hr (by omega) (by omega)
  rw [mul_div_cancel_right₀ _ hr'.ne'] at h₁
  exact h₀.trans h₁

theorem amplitude_bound (a : Growth ν α C) (b : ℕ) (hb : 1 ≤ b) {p : ℕ} (ha : 0 < A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {s r d : ℕ} {Y : Ω → ℝ}, 1 ≤ s → 1 ≤ r → 128*r ≤ d →
      2*(b*s) ≤ d → (∀ x, 0 ≤ Y x) → (∀ x, Y x ≤ 2) →
      (2*r ≤ b*s → (∫ x, Y x^p ∂μ) ≤ (A*amplitude ν (b*s)/amplitude ν r)^p) →
      (∫ x, Y x^p ∂μ) ≤ (L * (amplitude ν d / amplitude ν r) * ((d:ℝ)/s)^2)^p :=
  amplitude_bound_of_le a b hb zero_le_two ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
