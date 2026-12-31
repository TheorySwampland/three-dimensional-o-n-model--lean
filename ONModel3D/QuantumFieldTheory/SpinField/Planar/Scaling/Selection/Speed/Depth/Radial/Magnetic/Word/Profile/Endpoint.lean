module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel

/-! At both endpoints the finite experiment uses the genuine
marked response divided by its own mass and its own pair unit.
The original formal units disappear from the target forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open scoped Classical

namespace Panel

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (g : T.Test → X → Direction) (u : T.Test → ℝ)
    (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hu : T.Positive u)
    (x : X)

local notation "W" => T.ordinary g u hg hq hu
local notation "Q" => base ∘ g

def score (o : T.Ω) (i : T.I) :=
  u (T.marked o i) / (u (T.marginal o i) * Real.sqrt (u (T.pair i)))

def total (u : T.Test → ℝ) :=
  ∑ o ∈ T.atoms, u (T.joint o) * ∏ i ∈ T.legs, T.score u o i

theorem end_score (o : T.Ω) (i : T.I) :
    (((W).table x).leg o i).F = T.score u o i := by
  have hr := hq.pair i
  have hh := hq.margin o i
  dsimp only [Function.comp_apply] at hr hh
  change T.scale g o i * u (T.marked o i) /
    ((base (g (T.marginal o i)))⁻¹ * u (T.marginal o i) *
      Real.sqrt ((base (g (T.pair i)))⁻¹ * u (T.pair i))) = _
  rw [Real.sqrt_mul (inv_nonneg.mpr hr.le),Real.sqrt_inv,score,scale,mul_inv]
  have hs := Real.sqrt_pos.mpr hr
  rw [show (base (g (T.marginal o i)))⁻¹ * u (T.marginal o i) *
      ((Real.sqrt (base (g (T.pair i))))⁻¹ * Real.sqrt (u (T.pair i))) =
      ((base (g (T.marginal o i)))⁻¹ * (Real.sqrt (base (g (T.pair i))))⁻¹) *
        (u (T.marginal o i) * Real.sqrt (u (T.pair i))) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem start_score (o : T.Ω) (i : T.I) :
    coeff 0 (((W).table x).leg o i).f = T.score Q o i := by
  let a := T.input g u hg hq hu o i x
  have he := congrArg (coeff 0) a.marked_eq
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_mul,
    ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply,a.forecast.marginal,a.forecast.root,one_mul,one_mul] at he
  refine he.trans ?_
  change coeff 0 (C (T.scale g o i) * g (T.marked o i) x) = _
  rw [coeff_C_mul,coeff_zero_eq_constantCoeff_apply,(hg _).fixed,
    ← coeff_zero_eq_constantCoeff_apply,score,div_eq_mul_inv,mul_comm]
  rfl

theorem end_total : ((W).table x).prediction = T.total u := by
  change (∑ o ∈ T.atoms, u (T.joint o) * ∏ i ∈ T.legs, (((W).table x).leg o i).F) = _
  simp only [end_score]
  rfl

theorem start_total : ((W).table x).actual.prediction = T.total Q := by
  change (∑ o ∈ T.atoms, Q (T.joint o) *
    ∏ i ∈ T.legs, coeff 0 (((W).table x).leg o i).f) = _
  simp only [start_score]
  rfl

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
