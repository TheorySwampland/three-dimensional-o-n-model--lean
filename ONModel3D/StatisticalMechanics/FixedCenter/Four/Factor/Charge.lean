module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Magnetization
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quadratic

/-! The two real signs for the longitudinal component of the complex
charge. Their squared product readings add to the quadratic harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang
open Moderate.Compare (continuous_coord)
open LayerBridge.Capacity (mean_add mean_sub mean_const_mul)

variable {I : Type} {N : ℕ+} {a b : Fin N} {s : ℝ}

def leg (a b : Fin N) (i : I) (s : ℝ) (σ : I → Spin N) : ℂ :=
  ((s * (σ i).val a : ℝ) : ℂ) - Complex.I * ((σ i).val b : ℂ)

theorem leg_re (a b : Fin N) (i : I) (s : ℝ) (σ : I → Spin N) :
    (leg a b i s σ).re = s * (σ i).val a := by simp [leg]

theorem leg_im (a b : Fin N) (i : I) (s : ℝ) (σ : I → Spin N) :
    (leg a b i s σ).im = -(σ i).val b := by simp [leg]

theorem leg_square (a b : Fin N) (i : I) (hs : |s| = 1) (σ : I → Spin N) :
    (leg a b i s σ ^ 2).re = Five.Harmonic.second a b (σ i) := by
  have he : s^2 = 1 := by rw [← sq_abs, hs, one_pow]
  rw [sq, Complex.mul_re, leg_re, leg_im, Five.Harmonic.second, ← sq, mul_pow, he]
  ring

theorem continuous_leg (a b : Fin N) (i : I) (s : ℝ) : Continuous (leg a b i s) := by
  unfold leg
  fun_prop

variable [Fintype I] {H : (I → Spin N) → ℝ}

theorem exists_leg (hab : a ≠ b) (i : I) (hs : |s| = 1) :
    ∃ u ∈ causal I b, signal b u = leg a b i s := by
  classical
  let f : I → ℝ := Pi.single i (1:ℝ)
  have hf (k : I) : 0 ≤ f k := by
    simp only [f, Pi.single_apply]
    split <;> positivity
  have he (c : Fin N) (σ : I → Spin N) : projection f c σ = (σ i).val c := by
    simp [projection, f, Pi.single_apply]
  refine ⟨_,causal_beam hf hab.symm hs.le,funext fun σ => ?_⟩
  rw [signal_signed hab.symm, he, he]
  rfl

theorem mixed_leg (H : (I → Spin N) → ℝ) (a b : Fin N) (i j : I) (s : ℝ) :
    mixed H (leg a b i 1) (leg a b j s) 1 0 = mean H (fun σ => (σ i).val a) ∧
    mixed H (leg a b i 1) (leg a b j s) 0 1 = s * mean H (fun σ => (σ j).val a) := by
  simp only [mixed, pow_one, pow_zero, one_mul, mul_one, leg_re, mean_const_mul, and_self]

theorem mixed_second (H : (I → Spin N) → ℝ) (a b : Fin N) (i j : I) (hs : |s| = 1) :
    mixed H (leg a b i 1) (leg a b j s) 2 0 =
      mean H (fun σ => Five.Harmonic.second a b (σ i)) ∧
    mixed H (leg a b i 1) (leg a b j s) 0 2 =
      mean H (fun σ => Five.Harmonic.second a b (σ j)) := by
  simp only [mixed, pow_zero, one_mul, mul_one, leg_square a b i abs_one,
    leg_square a b j hs, and_self]

theorem mixed_pair (hH : Continuous H) (a b : Fin N) (i j : I) (s : ℝ) :
    mixed H (leg a b i 1) (leg a b j s) 1 1 =
      s * mean H (fun σ => (σ i).val a * (σ j).val a) -
        mean H (fun σ => (σ i).val b * (σ j).val b) := by
  have he (σ : I → Spin N) : (leg a b i 1 σ * leg a b j s σ).re =
      s * ((σ i).val a * (σ j).val a) - (σ i).val b * (σ j).val b := by
    rw [Complex.mul_re, leg_re, leg_im, leg_re, leg_im]
    ring
  simp only [mixed, pow_one, he]
  rw [mean_sub H (hH := hH) (hF := by fun_prop) (hG := by fun_prop), mean_const_mul]

theorem mixed_add (hH : Continuous H) (a b : Fin N) (i j : I) :
    mixed H (leg a b i 1) (leg a b j 1) 2 2 + mixed H (leg a b i 1) (leg a b j (-1)) 2 2 =
      2 * mean H (fun σ => Five.Harmonic.second a b (σ i) * Five.Harmonic.second a b (σ j)) := by
  have hc (s : ℝ) : Continuous fun σ => ((leg a b i 1 σ)^2 * (leg a b j s σ)^2).re :=
    Complex.continuous_re.comp (((continuous_leg _ _ _ _).pow 2).mul
      ((continuous_leg _ _ _ _).pow 2))
  rw [mixed, mixed, ← mean_add H (hc 1) (hc (-1)) hH, ← mean_const_mul]
  refine congrArg (mean H) (funext fun σ => ?_)
  simp only [Complex.mul_re, leg_square a b i abs_one, leg_square a b j abs_one,
    leg_square a b j (show |(-1:ℝ)| = 1 by simp)]
  simp only [sq, Complex.mul_im, leg_re, leg_im]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
