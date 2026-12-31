module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the exponential tail and all powers of a logarithmic panel
by one choice of its lower radius. Larger supports pay a fixed extra
power of their own radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Filter
open Recovery.Layer.Band.Tree (le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance
open Real (exp log)

structure Window (a L R j : ℕ) (T τ c y : ℝ) (M : ℕ) : Prop where
  initial : R ≤ M
  lower : T*(1-log y) ≤ M
  upper : 2*(M:ℝ) ≤ y^(-τ)
  small : exp (-(c*M)) ≤ y^j
  price : (1+(M:ℝ)+L)^a ≤ y⁻¹

variable {a b L R j M n : ℕ} {T τ c y B : ℝ}

theorem windows (a L R j : ℕ) (hT : 0 < T) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ η > (0:ℝ), ∀ y > (0:ℝ), y ≤ η → ∃ M, Window a L R j T τ c y M := by
  let B := 2*T + R + j/c
  have hB : 0 < B := by unfold B; positivity
  have hg := eventual_growth hB 0 a (by positivity : 0 ≤ (1+(L:ℝ))^a)
  have hu := eventual_growth (div_pos hB hτ) 0 1 (show (0:ℝ) ≤ 2 from zero_le_two)
  have hv : Tendsto (fun x : ℝ => τ*x) atTop atTop := tendsto_id.const_mul_atTop hτ
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 ((hg.and (hv.eventually hu)).and (eventually_ge_atTop 1))
  refine ⟨exp (-x₀),Real.exp_pos _,?_⟩
  intro y hy hy'
  let x := -log y
  have hx : x₀ ≤ x := by unfold x; linarith only [(Real.log_le_iff_le_exp hy).mpr hy']
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx₀ x hx
  let M := logRadius B x
  have hm : B*x ≤ M := logRadius_lower _ _
  have h₄ : B ≤ M := (le_mul_of_one_le_right hB.le h₃).trans hm
  have h₅ : 0 ≤ (j:ℝ)/c := by positivity
  have h₆ : 0 ≤ x := zero_le_one.trans h₃
  refine ⟨M,?_,?_,?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    unfold B at h₄
    linarith only [h₄,h₅,hT]
  · change T*(1+x) ≤ _
    unfold B at hm
    linarith only [hm,mul_le_mul_of_nonneg_left h₃ hT.le,mul_nonneg h₅ h₆,
      mul_nonneg (Nat.cast_nonneg R) h₆]
  · have he : logRadius (B/τ) (τ*x) = M := by
      unfold M logRadius
      rw [← mul_assoc,div_mul_cancel₀ _ hτ.ne']
    change ∀ n ≤ Recovery.Layer.Band.Tree.combine (128*logRadius (B/τ) (τ*x)) 0,
      (2:ℝ)*(1+(n:ℝ))^1 ≤ exp (τ*x) at h₂
    rw [he] at h₂
    have hb := h₂ M ((by omega : M ≤ 128*M).trans (le_combine _ _))
    rw [pow_one] at hb
    rw [Real.rpow_def_of_pos hy,show log y * -τ = τ*x by unfold x; ring]
    linarith only [hb]
  · have hf : (j:ℝ)/c ≤ B := by unfold B; exact le_add_of_nonneg_left (by positivity)
    have hh := (mul_le_mul_of_nonneg_right hf h₆).trans hm
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hh
    rw [← Real.exp_log hy,← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by unfold x at hh; linarith only [hh])
  have hb := h₁ M ((by omega : M ≤ 128*M).trans (le_combine _ _))
  rw [← mul_pow] at hb
  have he : exp x = y⁻¹ := by rw [show x = -log y from rfl,Real.exp_neg,Real.exp_log hy]
  rw [he] at hb
  exact (pow_le_pow_left₀ (by positivity)
    (by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg M)] :
      1+(M:ℝ)+L ≤ (1+(L:ℝ))*(1+M)) a).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
