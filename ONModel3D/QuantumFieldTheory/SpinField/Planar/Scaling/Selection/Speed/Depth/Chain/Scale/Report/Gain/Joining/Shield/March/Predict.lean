module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Rule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed local prediction controls a posterior, by averaging over
its own raw boundary. Both posteriors use the same prediction when
the local prefixes agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open MeasureTheory ProbabilityTheory
open Frontier (Bounded Reads Compare)
open Sweep (Quiet gap)
open Stress.Fixed.Gap.Report (Test)
open scoped ProbabilityTheory

variable {Ω A : Type} [MeasurableSpace Ω] {μ ν ξ : Measure Ω} {a : Ω → A}
    {J : Ω → ℝ} {θ d : ℝ} {P Q : Kernel Ω Ω}

def Predicts (μ ξ : Measure Ω) (a : Ω → A) (J : Ω → ℝ) (θ : ℝ) : Prop :=
  Compare μ ξ a (θ/4 + ∫ x, J x ∂μ)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] in
theorem predicts [IsMarkovKernel P] (hθ : 0 ≤ θ) (hj : Bounded J)
    (hi : ∀ f, Bounded f → Reads a f →
      (∫ x, ∫ y, f y ∂P x ∂μ) = ∫ y, f y ∂μ)
    (hc : ∀ᵐ x ∂μ, J x = 1 ∨ Compare (P x) ξ a (θ/4)) :
    Predicts μ ξ a J θ := by
  intro f hf hr
  rw [← hi f hf hr]
  let c := (∫ y, f y ∂ξ) + θ/4
  have hn : 0 ≤ c := add_nonneg (integral_nonneg hf.lower) (by positivity)
  have hu : (∫ x, ∫ y, f y ∂P x ∂μ) ≤ ∫ x, c + J x ∂μ := by
    refine integral_mono_ae ((hf.average P).integrable _)
      ((integrable_const c).add (hj.integrable μ)) ?_
    filter_upwards [hc] with x hx
    rcases hx with hx|hx
    · change (∫ y, f y ∂P x) ≤ c + J x
      rw [hx]
      exact ((hf.average P).upper x).trans (le_add_of_nonneg_left hn)
    exact (hx f hf hr).trans (le_add_of_nonneg_right (hj.lower x))
  rw [integral_add (integrable_const c) (hj.integrable μ),integral_const,probReal_univ,one_smul] at hu
  exact hu.trans_eq (add_assoc _ _ _)

omit [IsProbabilityMeasure μ] in
theorem comparison (hu : Predicts μ ξ a J θ) (hv : Predicts ν ξ a J θ)
    (h : (∫ x, J x ∂μ) + (∫ y, J y ∂ν) ≤ θ/2) : Compare μ ν a θ := by
  intro f hf hr
  have hb : Bounded (fun x => 1 - f x) :=
    ⟨measurable_const.sub hf.measurable,fun x => sub_nonneg.mpr (hf.upper x),
      fun x => sub_le_self _ (hf.lower x)⟩
  have ht := hv _ hb (fun x y he => congrArg (1 - ·) (hr x y he))
  rw [integral_sub (integrable_const _) (hf.integrable ν),
    integral_sub (integrable_const _) (hf.integrable ξ),integral_const,integral_const,
    probReal_univ,probReal_univ,one_smul] at ht
  linarith only [ht,hu f hf hr,h]

omit [IsProbabilityMeasure ξ] in
theorem quiet (hc : Compare μ ν a θ) (hq : ∀ x y, a x = a y → Q x = Q y) :
    Quiet μ ν θ Q := by
  refine ⟨fun x y => a x = a y,hq,?_⟩
  intro d hd t ht hr
  unfold gap
  rcases hd.eq_or_lt with he|hd
  · have hz : t = fun _ => 0 := funext fun x => abs_nonpos_iff.mp ((ht.2 x).trans_eq he.symm)
    simp [hz,← he]
  let f := fun x => (t x + d) / (2*d)
  have hf : Bounded f := by
    refine ⟨(ht.1.add measurable_const).div_const _,fun x => ?_,fun x => ?_⟩
    · exact div_nonneg (by linarith only [(abs_le.mp (ht.2 x)).1]) (by positivity)
    exact (div_le_one (by positivity)).mpr (by linarith only [(abs_le.mp (ht.2 x)).2])
  have hi (u : Measure Ω) [IsProbabilityMeasure u] :
      (∫ x, f x ∂u) = ((∫ x, t x ∂u) + d)/(2*d) := by
    unfold f
    rw [integral_div,integral_add (ht.integrable u) (integrable_const _),integral_const,
      probReal_univ,one_smul]
  have he := hc f hf (fun x y h => by unfold f; rw [hr x y h])
  rw [hi μ,hi ν,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity)] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
