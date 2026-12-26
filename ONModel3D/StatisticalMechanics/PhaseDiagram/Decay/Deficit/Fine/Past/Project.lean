module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Square
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Mirror

/-! A test measurable in the past only reads the projected product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

open QuantumFieldTheory.SpinField.OrderedPhase.Wick (abs_integral_mul_le_sqrt)

theorem test {F Z : SpinConfiguration N → ℝ} {u B : ℝ} (hf : Tame F)
    (hz : Measurable[past N p] Z) (hb : ∀ σ, |Z σ| ≤ B)
    (hu : 0 ≤ u) (h : (∫ σ, condExp (past N p) ν.toMeasure F σ ^ 2 ∂ν.toMeasure) ≤ u^2) :
    |∫ σ, F σ * Z σ ∂ν.toMeasure| ≤ u * B := by
  have ht : Tame Z := ⟨hz.mono (Screen.past_le p) le_rfl,_,hb⟩
  have hB := (abs_nonneg _).trans (hb ν.toMeasure.nonempty_of_neZero.some)
  have hZ : (∫ σ, Z σ ^ 2 ∂ν.toMeasure) ≤ B^2 := by
    refine le_trans (integral_mono (ht.pow 2).integrable (integrable_const (B^2)) ?_) ?_
    · intro σ
      exact sq_le_sq.mpr ((hb σ).trans (le_abs_self B))
    simp
  rw [Stiffness.Markov.integral_mul_condExp (U := Stiffness.Markov.lower 0 p)
    hf.integrable hz.stronglyMeasurable (hf.mul ht).integrable]
  have h₂ := (tame_lp hf ν.toMeasure 2).condExp (m := past N p) (by norm_num)
  exact (abs_integral_mul_le_sqrt h₂.integrable_sq (ht.pow 2).integrable).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hu,h⟩) (Real.sqrt_le_iff.mpr ⟨hB,hZ⟩)
      (Real.sqrt_nonneg _) hu)

theorem pay (hp : P.Fits) (hq : 2 ≤ q) (hk : P.K = k*q) (l : ℕ) :
    P.gain l * Mirror.Merge.mass P.K ≤ ((rated P k).gain l)^q := by
  have hu : 1 ≤ 1 + P.Λ := by linarith [hp.one]
  have hv : Mirror.Merge.mass P.K ≤ 1 + P.Λ := add_le_add_right hp.norm _
  have hw : (1 + P.Λ) * Mirror.Merge.mass P.K ≤ (1 + P.Λ)^q := by
    refine le_trans ?_ (pow_le_pow_right₀ hu hq)
    rw [sq]; exact mul_le_mul_of_nonneg_left hv (by linarith)
  have ha := hp.gain_pos l
  unfold Param.gain at ha ⊢
  dsimp only [rated, Param.ratio] at ha ⊢
  rw [mul_right_comm, mul_pow, ← pow_mul,← hk]
  exact mul_le_mul_of_nonneg_right hw (nonneg_of_mul_nonneg_right ha.le (by linarith))

theorem promote (hp : P.Fits) (hf : (rated P k).Fits) (hq : 2 ≤ q)
    (hk : P.K = k*q) (l : ℕ) : P.gain l ≤ (rated P k).gain l :=
  (le_mul_of_one_le_right (hp.gain_pos l).le (show 1 ≤ Mirror.Merge.mass P.K by
    unfold Mirror.Merge.mass; exact le_add_of_nonneg_right (by positivity))).trans
    ((pay hp hq hk l).trans (pow_le_of_le_one (hf.gain_pos l).le (hf.gain_le l) (by omega)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
