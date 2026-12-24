module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.SignedMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Difference quotients of a mixture of damped cosine sums. The denominators
are positive and affine in the cosine for either sign of the spectral
variable, so the three-point inequality follows by integrating over pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory

/-- The squared distance of a point of the unit circle with real part `y` from `η`. -/
def denom (η y : ℝ) : ℝ := 1 + η^2 - 2 * η * y

/-- The real part of `z / (1 - η z)` at a point of the unit circle with real part `y`. -/
def mode (η y : ℝ) : ℝ := (y - η) / denom η y

theorem denom_pos {η y : ℝ} (hη : |η| < 1) (hy : |y| ≤ 1) : 0 < denom η y := by
  have h₁ : |η * y| ≤ |η| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  have h₂ := (le_abs_self (η * y)).trans h₁
  have h₃ : 0 < (1 - |η|)^2 := by
    have : 0 < 1 - |η| := sub_pos.mpr hη
    positivity
  rw [denom]
  nlinarith [sq_abs η]

theorem mode_sub {η y b : ℝ} (hη : |η| < 1) (hy : |y| ≤ 1) (hb : |b| ≤ 1) :
    mode η y - mode η b = (y - b) * ((1 - η^2) / denom η b / denom η y) := by
  have h₁ := (denom_pos hη hy).ne'
  have h₂ := (denom_pos hη hb).ne'
  unfold mode
  field_simp
  unfold denom
  ring

/-- The two-variable form of concavity for a harmonic mean of affine functions. -/
theorem pair_nonneg {η θ x y z u v : ℝ} (hη : |η| < 1) (hθ : |θ| < 1) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hyx : y ≤ x) (hzy : z ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (x - z) * (u / denom η x * (v / denom θ z) + u / denom η z * (v / denom θ x)) -
      ((y - z) * (u / denom η y * (v / denom θ z) + u / denom η z * (v / denom θ y)) +
        (x - y) * (u / denom η y * (v / denom θ x) + u / denom η x * (v / denom θ y))) := by
  have a₁ := denom_pos hη hx
  have a₂ := denom_pos hη hy
  have a₃ := denom_pos hη hz
  have b₁ := denom_pos hθ hx
  have b₂ := denom_pos hθ hy
  have b₃ := denom_pos hθ hz
  have he : (x - z) * (u / denom η x * (v / denom θ z) + u / denom η z * (v / denom θ x)) -
      ((y - z) * (u / denom η y * (v / denom θ z) + u / denom η z * (v / denom θ y)) +
        (x - y) * (u / denom η y * (v / denom θ x) + u / denom η x * (v / denom θ y))) =
      u * v * (x - y) * (y - z) * (x - z) * (2 * ((1 + η^2) * θ - (1 + θ^2) * η))^2 /
        (denom η x * denom η y * denom η z * (denom θ x * denom θ y * denom θ z)) := by
    field_simp
    unfold denom
    ring
  rw [he]
  have := sub_nonneg.mpr hyx
  have := sub_nonneg.mpr hzy
  have := sub_nonneg.mpr (hzy.trans hyx)
  positivity

theorem continuous_denom {Ω : Type} [TopologicalSpace Ω] {η : Ω → ℝ} (hc : Continuous η) (y : ℝ) :
    Continuous fun t => denom (η t) y := by
  unfold denom
  fun_prop

local notation "Ω" => Set.Icc (0:ℝ) 1

variable (μ : Measure Ω) {η : Ω → ℝ}

/-- The weighted mixture obtained by subtracting the value at `b`. -/
def mixture (η : Ω → ℝ) (b y : ℝ) : ℝ := ∫ t, (1 - η t^2) / denom (η t) b / denom (η t) y ∂μ

private theorem continuous_weight (hc : Continuous η) (hη : ∀ t, |η t| < 1) {b y : ℝ}
    (hb : |b| ≤ 1) (hy : |y| ≤ 1) :
    Continuous fun t => (1 - η t^2) / denom (η t) b / denom (η t) y :=
  ((continuous_const.sub (hc.pow 2)).div (continuous_denom hc b) fun t =>
    (denom_pos (hη t) hb).ne').div (continuous_denom hc y) fun t => (denom_pos (hη t) hy).ne'

private theorem weight_nonneg {θ b : ℝ} (hθ : |θ| < 1) (hb : |b| ≤ 1) :
    0 ≤ (1 - θ^2) / denom θ b := by
  refine div_nonneg (sub_nonneg.mpr ?_) (denom_pos hθ hb).le
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hθ.le

theorem mixture_nonneg (hη : ∀ t, |η t| < 1) {b y : ℝ} (hb : |b| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ mixture μ η b y :=
  integral_nonneg fun t => div_nonneg (weight_nonneg (hη t) hb) (denom_pos (hη t) hy).le

variable [IsFiniteMeasure μ]

theorem integral_mode_sub (hc : Continuous η) (hη : ∀ t, |η t| < 1) {b y : ℝ}
    (hb : |b| ≤ 1) (hy : |y| ≤ 1) :
    (∫ t, mode (η t) y ∂μ) - (∫ t, mode (η t) b ∂μ) = (y - b) * mixture μ η b y := by
  have hm {y : ℝ} (hy : |y| ≤ 1) : Integrable (fun t => mode (η t) y) μ :=
    ((continuous_const.sub hc).div (continuous_denom hc y) fun t =>
      (denom_pos (hη t) hy).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub (hm hy) (hm hb), mixture, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => mode_sub (hη t) hy hb)

theorem mixture_three (hc : Continuous η) (hη : ∀ t, |η t| < 1) {b x y z : ℝ} (hb : |b| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hyx : y ≤ x) (hzy : z ≤ y) :
    mixture μ η b y * ((y - z) * mixture μ η b z + (x - y) * mixture μ η b x) ≤
      (x - z) * (mixture μ η b x * mixture μ η b z) := by
  let g (y : ℝ) (t : Ω) := (1 - η t^2) / denom (η t) b / denom (η t) y
  have hg {y : ℝ} (hy : |y| ≤ 1) : Integrable (g y) μ :=
    (continuous_weight hc hη hb hy).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi {y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
      Integrable (fun p : Ω × Ω => g y p.1 * g z p.2) (μ.prod μ) := (hg hy).mul_prod (hg hz)
  have he (y z : ℝ) : (∫ p : Ω × Ω, g y p.1 * g z p.2 ∂μ.prod μ) =
      mixture μ η b y * mixture μ η b z := integral_prod_mul _ _
  have hs {y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
      Integrable (fun p : Ω × Ω => g y p.1 * g z p.2 + g z p.1 * g y p.2) (μ.prod μ) :=
    (hi hy hz).add (hi hz hy)
  have h₂ : Integrable (fun p : Ω × Ω => (y - z) * (g y p.1 * g z p.2 + g z p.1 * g y p.2) +
      (x - y) * (g y p.1 * g x p.2 + g x p.1 * g y p.2)) (μ.prod μ) :=
    ((hs hy hz).const_mul _).add ((hs hy hx).const_mul _)
  have h₀ : 0 ≤ ∫ p : Ω × Ω, (x - z) * (g x p.1 * g z p.2 + g z p.1 * g x p.2) -
      ((y - z) * (g y p.1 * g z p.2 + g z p.1 * g y p.2) +
        (x - y) * (g y p.1 * g x p.2 + g x p.1 * g y p.2)) ∂μ.prod μ :=
    integral_nonneg fun p => pair_nonneg (hη p.1) (hη p.2) hx hy hz hyx hzy
      (weight_nonneg (hη p.1) hb) (weight_nonneg (hη p.2) hb)
  rw [integral_sub ((hs hx hz).const_mul _) h₂,
    integral_add ((hs hy hz).const_mul _) ((hs hy hx).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add (hi hx hz) (hi hz hx),
    integral_add (hi hy hz) (hi hz hy), integral_add (hi hy hx) (hi hx hy)] at h₀
  simp only [he] at h₀
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
