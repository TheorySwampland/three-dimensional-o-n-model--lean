module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Draw
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy–Schwarz for selected first approaches. Only continuity
or measurability of the continuations is needed globally. Their
local inequality is tested on actual entrances. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory Scaling.Thermal.Length.Weak.Choose
open scoped ENNReal

variable {B R V : ℝ≥0∞} {u D : ℝ}

private theorem bill_line (hu : 0 < u) (hD : 0 ≤ D)
    (hB : B ≠ ⊤) (hR : R ≠ ⊤) (hV : V ≠ ⊤)
    (h : (B.toReal*u)^2 ≤ D * R.toReal * V.toReal) (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (2*x*u) * B ≤ ENNReal.ofReal (x^2) * R + ENNReal.ofReal D * V := by
  have hr := ENNReal.mul_ne_top (a := ENNReal.ofReal (x^2)) ENNReal.ofReal_ne_top hR
  have hv := ENNReal.mul_ne_top (a := ENNReal.ofReal D) ENNReal.ofReal_ne_top hV
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
      (ENNReal.add_ne_top.mpr ⟨hr,hv⟩), ENNReal.toReal_add hr hv]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ 2*x*u by positivity),
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal hD]
  have he := quadratic (a := R.toReal) (c := D*V.toReal) ENNReal.toReal_nonneg (mul_nonneg hD ENNReal.toReal_nonneg)
    (h.trans_eq (by ring)) x
  linarith only [he]

private theorem bound_of_lines (hu : 0 < u) (hD : 0 ≤ D) (hR : R ≠ ⊤) (hV : V ≠ ⊤)
    (h : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (2*x*u) * B ≤
      ENNReal.ofReal (x^2) * R + ENNReal.ofReal D * V) :
    B ≠ ⊤ ∧ (B.toReal * u)^2 ≤ D * R.toReal * V.toReal := by
  have hr (x : ℝ) := ENNReal.mul_ne_top (a := ENNReal.ofReal (x^2)) ENNReal.ofReal_ne_top hR
  have hv := ENNReal.mul_ne_top (a := ENNReal.ofReal D) ENNReal.ofReal_ne_top hV
  have h₁ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hr 1,hv⟩) (h 1 zero_le_one)
  refine ⟨(ENNReal.lt_top_of_mul_ne_top_right h₁
    (ENNReal.ofReal_pos.mpr (by positivity)).ne').ne,?_⟩
  have h₂ : ∀ x : ℝ, 0 ≤ R.toReal * (x*x) + (-2 * (B.toReal*u)) * x + D * V.toReal := by
    intro x
    rcases le_total 0 x with hx|hx
    · have hw := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hr x,hv⟩) (h x hx)
      rw [ENNReal.toReal_add (hr x) hv] at hw
      simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ 2*x*u by positivity),
        ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal hD] at hw
      linarith only [hw]
    exact add_nonneg (add_nonneg (mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg x))
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by positivity)) hx)) (by positivity)
  have hd := discrim_le_zero h₂
  unfold discrim at hd
  linarith only [hd]

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {Z : Finset α} {w : α → ℝ} {A : α → I → Prop} {Q : ℝ}
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {a b : I}
    {F H J : α → I → (I → ℝ) → ℝ≥0∞}

theorem draw_balance (hq : 0 ≤ q) (ha : ∀ z ∈ Z, ¬ A z a)
    (hu : 0 < u) (hD : 0 ≤ D)
    (hF : ∀ z j, Measurable (F z j)) (hH : ∀ z j, Measurable (H z j))
    (hJ : ∀ z j, Measurable (J z j))
    (hr : draw Z w A Q G q a b H ≠ ⊤)
    (hv : draw Z w A Q G q a b J ≠ ⊤)
    (h : ∀ z ∈ Z, ∀ j r, At G q b (A z) j r →
      F z j r ≠ ⊤ ∧ H z j r ≠ ⊤ ∧ J z j r ≠ ⊤ ∧
      ((F z j r).toReal*u)^2 ≤ D * (H z j r).toReal * (J z j r).toReal) :
    draw Z w A Q G q a b F ≠ ⊤ ∧
      ((draw Z w A Q G q a b F).toReal*u)^2 ≤
        D * (draw Z w A Q G q a b H).toReal * (draw Z w A Q G q a b J).toReal := by
  refine bound_of_lines hu hD hr hv fun x hx => ?_
  rw [← draw_mul Z w A Q G q a b _ hF,← draw_mul Z w A Q G q a b _ hH,
    ← draw_mul Z w A Q G q a b _ hJ]
  have h₁ (z j) : Measurable fun r => ENNReal.ofReal (x^2) * H z j r :=
    measurable_const.mul (hH z j)
  have h₂ (z j) : Measurable fun r => ENNReal.ofReal D * J z j r :=
    measurable_const.mul (hJ z j)
  rw [← draw_add Z w A Q G q a b h₁ h₂]
  refine draw_mono hq ha fun z hz j r he => ?_
  obtain ⟨h₀,h₃,h₄,h₅⟩ := h z hz j r he
  exact bill_line hu hD h₀ h₃ h₄ h₅ x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
