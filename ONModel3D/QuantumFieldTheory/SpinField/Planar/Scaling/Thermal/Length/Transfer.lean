module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Window

/-! Round both ends down. Only the unconditioned sliding upper bound
is applied beyond the mass window. Thus the endpoint of the dyadic
estimate can stay inside the original window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical NonGaussian.Budget
open NonGaussian (betaChi)

/-- Uniform inner growth of the actual box sums on a finite dyadic prefix. -/
def Lower (D p A : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j → (2 : ℝ)^j * m β ≤ D →
    p * ((j : ℝ) - i) - A ≤ dyadicLog (X β) j - dyadicLog (X β) i

/-- Uniform outer growth on the same prefix. -/
def Upper (D q B : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j → (2 : ℝ)^j * m β ≤ D →
    dyadicLog (X β) j - dyadicLog (X β) i ≤ q * ((j : ℝ) - i) + B

variable {β D p q A B : ℝ} {r R i j : ℕ}

theorem dyadic_mono (hb : β ∈ Set.Ioc 0 betaChi) (hij : i ≤ j)
    (hj : (2 : ℝ)^j * m β ≤ D) : (2 : ℝ)^i * m β ≤ D :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) (m_nonneg hb)).trans hj

theorem dyadic_window (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ R) (hR : (R : ℝ) * m β ≤ D) :
    (2 : ℝ)^(Nat.log 2 R) * m β ≤ D := by
  simpa only [Nat.cast_pow, Nat.cast_two] using
    window_mono hb (Nat.pow_log_le_self 2 (show R ≠ 0 by omega)) hR

private theorem round_bound (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) :
    (Nat.log 2 r : ℝ) ≤ Real.logb 2 r ∧ Real.logb 2 r ≤ (Nat.log 2 r : ℝ) + 1 ∧
    dyadicLog (X β) (Nat.log 2 r) ≤ Real.logb 2 (X β r) ∧
    Real.logb 2 (X β r) ≤ dyadicLog (X β) (Nat.log 2 r) + (2 + Real.logb 2 slidingConstant) := by
  have hl : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self _ (by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  refine ⟨?_, ?_, Real.logb_le_logb_of_le one_lt_two (positive hb _) (mono hb hl), ?_⟩
  · rw [← Real.natFloor_logb_natCast, Nat.cast_two]
    exact Nat.floor_le (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hr))
  · rw [← Real.natFloor_logb_natCast, Nat.cast_two]
    exact (Nat.lt_floor_add_one _).le
  · have hx : Real.logb 2 (X β r) ≤ dyadicLog (X β) (Nat.log 2 r + 1) :=
      Real.logb_le_logb_of_le one_lt_two (positive hb _) (mono hb hu.le)
    have hd := dyadic_upper hb (Nat.le_succ (Nat.log 2 r))
    rw [Nat.cast_succ] at hd
    linarith only [hx,hd]

/-- A logarithmic error on each interval costs one constant factor,
independent of the number of dyadic steps. -/
theorem transfer (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : Lower D p A) (hu : Upper D q B) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi,
      ∀ r R : ℕ, 1 ≤ r → r ≤ R → (R : ℝ) * m β ≤ D →
        c * ((R : ℝ) / r)^p * X β r ≤ X β R ∧ X β R ≤ C * ((R : ℝ) / r)^q * X β r := by
  let K := 2 + Real.logb 2 slidingConstant
  refine ⟨(2 : ℝ)^(-(A + p + K)), by positivity, (2 : ℝ)^(B + q + K), by positivity, ?_⟩
  intro β hb r R hr hrR hm
  have hβ := in_band hb
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hx := positive hβ r
  have hy := positive hβ R
  have hw := dyadic_window hβ (hr.trans hrR) hm
  have hij := Nat.log_mono_right (b := 2) hrR
  obtain ⟨hlr,hur,hxr,hyr⟩ := round_bound hβ hr
  obtain ⟨hlR,huR,hxR,hyR⟩ := round_bound hβ (hr.trans hrR)
  constructor
  · apply (Real.logb_le_logb one_lt_two (by positivity) hy).mp
    rw [Real.logb_mul (by positivity) hx.ne', Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow two_pos (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_div hR'.ne' hr'.ne']
    unfold K
    linarith only [hl β hb _ _ hij hw, hyr, hxR, mul_le_mul_of_nonneg_left hlr hp,
      mul_le_mul_of_nonneg_left huR hp]
  · apply (Real.logb_le_logb one_lt_two hy (by positivity)).mp
    rw [Real.logb_mul (by positivity) hx.ne', Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow two_pos (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_div hR'.ne' hr'.ne']
    unfold K
    linarith only [hu β hb _ _ hij hw, hxr, hyR, mul_le_mul_of_nonneg_left hur hq,
      mul_le_mul_of_nonneg_left hlR hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
