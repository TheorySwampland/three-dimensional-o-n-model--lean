module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Result.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One pair of constants controls clipping, both local estimates
at a quarter of the retained width and the prediction error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics Carrier
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Real (exp)
open scoped Classical

variable {K A B C a b c : ℝ}

private theorem short_step (hA : 0 < A) (ha : 0 < a) :
    ∃ D > (0:ℝ), ∀ ℓ t : ℕ, ℓ ≤ 8*t →
      A*(1+(t:ℝ))^2*exp (-(a*t)) ≤ D*exp (-(a/16*ℓ)) := by
  obtain ⟨U,hU,hu⟩ := power_decay 2 ha
  refine ⟨A*U,by positivity,fun ℓ t ht => ?_⟩
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hu t (Nat.cast_nonneg _)).trans ?_) hA.le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hU.le
  have h : (ℓ:ℝ) ≤ 8*t := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

private theorem cover_rate (hA : 0 < A) (hC : A ≤ C) (ha : 3*c ≤ a) (ℓ : ℕ) :
    A*exp (-(a*ℓ)) ≤ siteRate C c ℓ :=
  mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hA.le.trans hC)

theorem exponential_cover (hK : 1 ≤ K) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ D : ℝ, 1 ≤ D ∧ K ≤ D ∧ ∃ d > (0:ℝ), ∀ ℓ t : ℕ, ℓ ≤ 8*t →
      A*(1+(t:ℝ))^2*exp (-(a*t)) ≤ siteRate D d ℓ ∧
      B*(1+(t:ℝ))^2*exp (-(b*t)) ≤ siteRate D d ℓ ∧
      C*exp (-(c*ℓ)) ≤ siteRate D d ℓ := by
  obtain ⟨U,hU,hu⟩ := short_step hA ha
  obtain ⟨V,hV,hv⟩ := short_step hB hb
  let D := K+U+V+C
  let d := min (a/16) (min (b/16) c) / 3
  have hd : 0 < d := by unfold d; positivity
  have h₀ : 3*d ≤ min (a/16) (min (b/16) c) := by unfold d; linarith
  obtain ⟨ha',hb',hc'⟩ := show 3*d ≤ a/16 ∧ 3*d ≤ b/16 ∧ 3*d ≤ c by
    simpa only [le_min_iff] using h₀
  have hKD : K ≤ D := by unfold D; linarith
  refine ⟨D,hK.trans hKD,hKD,d,hd,fun ℓ t ht => ⟨?_,?_,?_⟩⟩
  · exact (hu ℓ t ht).trans (cover_rate hU (by unfold D; linarith) ha' ℓ)
  · exact (hv ℓ t ht).trans (cover_rate hV (by unfold D; linarith) hb' ℓ)
  · exact cover_rate hC (by unfold D; linarith) hc' ℓ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
