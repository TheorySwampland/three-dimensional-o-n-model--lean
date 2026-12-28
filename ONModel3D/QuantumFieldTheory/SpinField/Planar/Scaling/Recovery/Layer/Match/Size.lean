module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Ratio
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moment bounds for a letter, a magnetic reading, and the
difference formed using a common scalar coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics
open FixedCenter.Large.Cylinder (sq_integral_mul_le)
local notation "Ω" => SpinConfiguration 2

structure Size (μ π : ProbabilityMeasure Ω) (F : Ω → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  second : (∫ σ, F σ ^ 2 ∂μ.toMeasure) ≤ M
  fourth : (∫ σ, F σ ^ 4 ∂π.toMeasure) ≤ M^2

variable {μ π : ProbabilityMeasure Ω} {F G : Ω → ℝ} {M N : ℝ}

theorem Size.bounded (μ π : ProbabilityMeasure Ω) (h : ∀ σ, |F σ| ≤ 1) : Size μ π F 1 := by
  have hu (p : ProbabilityMeasure Ω) (n : ℕ) (hn : Even n) : (∫ σ, F σ ^ n ∂p.toMeasure) ≤ 1 := by
    refine (integral_mono_of_nonneg ?_ (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
    · exact .of_forall fun σ => hn.pow_nonneg _
    · exact .of_forall fun σ => (le_abs_self _).trans
        ((abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (h σ)))
  exact ⟨zero_le_one,hu μ 2 even_two,by simpa using hu π 4 (by decide)⟩

theorem Size.square (h : Size μ π F M) (hf : Continuous F) :
    (∫ σ, F σ ^ 2 ∂π.toMeasure) ≤ M := by
  refine le_of_sq_le_sq (le_trans ?_ h.fourth) h.nonneg
  simpa only [mul_one,one_pow,integral_const,probReal_univ,one_smul,Pi.pow_apply,← pow_mul] using
    sq_integral_mul_le (ρ := π.toMeasure) (hf.pow 2) (continuous_const (y := (1:ℝ)))

private theorem fourth_sub (a b l : ℝ) :
    (a-l*b)^4 ≤ 8 * (a^4 + l^4*b^4) := by
  have h : (a-l*b)^2 ≤ 2*(a^2+(l*b)^2) := by linarith only [sq_nonneg (a+l*b)]
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  linarith only [hh,sq_nonneg (a^2-(l*b)^2)]

theorem Size.sub (h : Size μ π F M) (g : Size μ π G N) (hf : Continuous F)
    (hg : Continuous G) (l : ℝ) :
    Size μ π (fun σ => F σ - l * G σ) (4 * (M + l^2 * N)) := by
  have hM := h.nonneg
  have hN := g.nonneg
  have hi (p : ProbabilityMeasure Ω) (n : ℕ) :
      Integrable (fun σ => F σ ^ n + l^n * G σ ^ n) p.toMeasure :=
    ((hf.pow _).add (continuous_const.mul (hg.pow _))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (p : ProbabilityMeasure Ω) (n : ℕ) :
      (∫ σ, F σ ^ n + l^n * G σ ^ n ∂p.toMeasure) =
        (∫ σ, F σ ^ n ∂p.toMeasure) + l^n * ∫ σ, G σ ^ n ∂p.toMeasure := by
    erw [integral_add ((hf.pow n).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hg.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _),
      integral_const_mul]
    rfl
  refine ⟨by positivity,?_,?_⟩
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((hi μ 2).const_mul 2) (ae_of_all _ fun σ => ?_)).trans ?_
    · dsimp only
      linarith only [sq_nonneg (F σ + l*G σ)]
    rw [integral_const_mul,he]
    linarith only [h.second,mul_le_mul_of_nonneg_left g.second (sq_nonneg l),hM,
      mul_nonneg (sq_nonneg l) hN]
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      ((hi π 4).const_mul 8) (ae_of_all _ fun σ => fourth_sub _ _ _)).trans ?_
    rw [integral_const_mul,he]
    linarith only [h.fourth,mul_le_mul_of_nonneg_left g.fourth
      (by positivity : 0 ≤ l^4),sq_nonneg M,sq_nonneg (l^2*N),
      mul_nonneg hM (mul_nonneg (sq_nonneg l) hN)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
