module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Square
import Mathlib.Tactic

/-! Transfer the normalized exponential test to the enlarged
reference law. Absolute continuity permits changing an almost
everywhere measurable test to a measurable version. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

theorem representative {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hF : Moment μ F 0) :
    ∃ f, Measurable f ∧ F =ᵐ[μ] f ∧ Moment μ f 0 := by
  obtain ⟨f,hf,he⟩ := hF.measurable
  refine ⟨f,hf,he,hf.aemeasurable,?_⟩
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hF.bound
  exact he.mono fun x hx => by simp only [hx]

theorem test (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (a : ℝ) {f : World N V E m → ℝ} (hm : Measurable f)
    (hf : Moment (G.law m Δ) f 0) :
    Moment (base G m Δ C R π)
      (fun z => f (out G z) - penalty G C a * count z) (Fintype.card E * Real.exp (-a)) := by
  refine ⟨((hm.comp (measurable_out G m)).sub
    (measurable_const.mul measurable_count)).aemeasurable, ?_⟩
  have he (z : Sample N V E m) :
      ENNReal.ofReal (Real.exp (f (out G z) - penalty G C a * count z)) =
      ENNReal.ofReal (Real.exp (-(penalty G C a) * count z)) *
        ENNReal.ofReal (Real.exp (f (out G z))) := by
    rw [neg_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_neg_add]
  simp only [he]
  refine (charged hd hC hκ hp a hm.exp.ennreal_ofReal).trans ?_
  refine (mul_le_mul_right hf.bound _).trans ?_
  rw [Real.exp_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_le_ofReal (allowance_le E a)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
