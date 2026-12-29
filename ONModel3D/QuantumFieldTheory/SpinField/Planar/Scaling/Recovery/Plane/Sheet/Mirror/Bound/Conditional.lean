module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Complex conditional means for the actual free state across a
coordinate plane. The real half-space Markov identities extend by the
real and imaginary coordinate maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stiffness.Markov (level lower upper mirror reindex mirror_apply)

local notation "Ω" => SpinConfiguration 2

/-- Reflection of the full spin configuration across a coordinate plane. -/
def reflection (j : Fin 3) (m : ℤ) : Ω → Ω := reindex (mirror j m)

/-- The two closed sides, indexed by whether the normal coordinate increases. -/
def half (right : Bool) (j : Fin 3) (m : ℤ) : Set Site := if right then upper j m else lower j m

def mean (ν : ProbabilityMeasure Ω) (j : Fin 3) (m : ℤ) (Z : Ω → ℂ) : Ω → ℂ :=
  ν.toMeasure[Z | observed 2 (level j m)]

variable {ν : ProbabilityMeasure Ω} {j : Fin 3} {m : ℤ} {Z F : Ω → ℂ}

theorem reflection_preserving (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) (m : ℤ) :
    MeasurePreserving (reflection j m) ν.toMeasure ν.toMeasure :=
  Stiffness.Markov.mirror_preserving betaChi_pos (Recovery.Plane.phase hν) j m

theorem reflection_read {b : Bool} (hZ : Measurable[observed 2 (half (!b) j m)] Z) :
    Measurable[observed 2 (half b j m)] (Z ∘ reflection j m) := by
  refine hZ.comp (Stiffness.Markov.measurable_reindex (e := mirror j m) fun x => ?_)
  cases b
  · change mirror j m x j ≤ m ↔ m ≤ x j
    rw [mirror_apply]
    omega
  · change m ≤ mirror j m x j ↔ x j ≤ m
    rw [mirror_apply]
    omega

private theorem condExp_parts {Ξ : Type*} {A B : MeasurableSpace Ξ} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {F Z : Ξ → ℂ}
    (hF : Integrable F μ) (hZ : Integrable Z μ)
    (hR : μ[Complex.re ∘ F | A] =ᵐ[μ]
      μ[Complex.re ∘ Z | B])
    (hI : μ[Complex.im ∘ F | A] =ᵐ[μ]
      μ[Complex.im ∘ Z | B]) :
    μ[F | A] =ᵐ[μ] μ[Z | B] := by
  filter_upwards [Complex.reCLM.comp_condExp_comm (m := A) hF,
    Complex.reCLM.comp_condExp_comm (m := B) hZ,
    Complex.imCLM.comp_condExp_comm (m := A) hF,
    Complex.imCLM.comp_condExp_comm (m := B) hZ, hR, hI] with σ fr zr fi zi hr hi
  exact Complex.ext (fr.trans (hr.trans zr.symm)) (fi.trans (hi.trans zi.symm))

theorem mean_half (hν : IsFreeBoundaryState betaChi ν) {b : Bool}
    (hZ : Integrable Z ν.toMeasure) (hm : Measurable[observed 2 (half (!b) j m)] Z) :
    ν.toMeasure[Z | observed 2 (half b j m)] =ᵐ[ν.toMeasure] mean ν j m Z := by
  have hre := (Complex.continuous_re.measurable.comp hm).stronglyMeasurable
  have him := (Complex.continuous_im.measurable.comp hm).stronglyMeasurable
  have hR := Complex.reCLM.integrable_comp hZ
  have hI := Complex.imCLM.integrable_comp hZ
  cases b
  · exact condExp_parts hZ hZ
      (Stiffness.Markov.given_lower betaChi_pos (Recovery.Plane.phase hν) j m hR hre)
      (Stiffness.Markov.given_lower betaChi_pos (Recovery.Plane.phase hν) j m hI him)
  · exact condExp_parts hZ hZ
      (Stiffness.Markov.given_upper betaChi_pos (Recovery.Plane.phase hν) j m hR hre)
      (Stiffness.Markov.given_upper betaChi_pos (Recovery.Plane.phase hν) j m hI him)

theorem mean_reflection (hν : IsFreeBoundaryState betaChi ν)
    (hZ : Integrable Z ν.toMeasure) : mean ν j m (Z ∘ reflection j m) =ᵐ[ν.toMeasure] mean ν j m Z := by
  refine condExp_parts ((reflection_preserving hν j m).integrable_comp_of_integrable hZ) hZ ?_ ?_
  · exact Stiffness.Markov.given_mirror betaChi_pos (Recovery.Plane.phase hν)
      (Complex.reCLM.integrable_comp hZ)
  · exact Stiffness.Markov.given_mirror betaChi_pos (Recovery.Plane.phase hν)
      (Complex.imCLM.integrable_comp hZ)

/-- An opposite-side test pairs with the conditional mean over the mirror plane. -/
theorem integral_mean (hν : IsFreeBoundaryState betaChi ν) {b : Bool}
    (hF : MemLp F 2 ν.toMeasure) (hFm : Measurable[observed 2 (half b j m)] F)
    (hZ : MemLp Z 2 ν.toMeasure) (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    (∫ σ, F σ * Z σ ∂ν.toMeasure) = ∫ σ, F σ * mean ν j m Z σ ∂ν.toMeasure := by
  refine (integral_condExp (observed_le 2 (half b j m))).symm.trans (integral_congr_ae ?_)
  refine (condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hFm.stronglyMeasurable (hF.integrable_mul hZ) (hZ.integrable one_le_two)).trans ?_
  filter_upwards [mean_half hν (hZ.integrable one_le_two) hZm] with σ hσ
  exact congrArg (F σ * ·) hσ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
