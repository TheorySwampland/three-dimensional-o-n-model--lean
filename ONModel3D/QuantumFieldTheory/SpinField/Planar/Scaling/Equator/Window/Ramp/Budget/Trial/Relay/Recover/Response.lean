module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Family

/-! A translated window tested against its complete sign-even density
is exactly the translated conditional expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude)
open Plan.Scale (State)
open Stress.Fixed (Observable)
open Smoothing.Spacing (Family)
open LayerBridge.Exterior (read)
open Distance (table)

variable {ν : State} {o u : Site} {A : ℝ} {r d b s : ℕ}
open Angle (signAverage joint_signAverage)
open LayerBridge.Exterior (continuous_read)

variable {D C : Finset Site} {x : Site}

theorem integral_even (hν : IsFreeBoundaryState betaChi ν) (h : C ⊆ D)
    (σ : SpinConfiguration 2) {F : Pattern 2 C → ℝ} (hF : Continuous F) :
    (∫ y, F y * signAverage betaChi ν D C σ y ∂base ν C) =
      ∫ τ, (F (read C τ) + F (read C (turn (-1) τ))) / 2
        ∂(updateLaw betaChi D σ).toMeasure := by
  have hi (τ) : Integrable (fun y => F y * channel betaChi ν D C τ y) (base ν C) :=
    (hF.mul (continuous_channel _ _ _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr := resamplesWindow_of_gibbs (free_isGibbs hν) C
  have hc : Continuous fun τ => F (read C τ) := hF.comp (continuous_read C)
  have ht : Continuous fun τ => F (read C (rotateConfig (XY.spinMul (-1)) τ)) :=
    hc.comp (rotateConfig (XY.spinMul (-1))).continuous
  simp only [signAverage, ← mul_div_assoc, mul_add, integral_div, integral_add (hi _) (hi _),
    integral_channel hr h _ hF, turn_rotate]
  rw [← rotate_updateLaw, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig _).measurable.aemeasurable hc.aestronglyMeasurable,
    integral_add (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ht.integrable_of_hasCompactSupport (.of_compactSpace _))]

theorem integral_moving (hν : IsFreeBoundaryState betaChi ν) (h : move x (box r) ⊆ D)
    (σ : SpinConfiguration 2) (f : C(Pattern 2 (box r), ℝ)) :
    (∫ y, f y * Distance.moving ν D r x σ y ∂base ν (box r)) =
      ∫ τ, symm f (shift x τ) ∂(updateLaw betaChi D σ).toMeasure := by
  let F (z : Pattern 2 (move x (box r))) := f (fun i => z (moveIndex x (box r) i))
  have hF : Continuous F :=
    f.continuous.comp (continuous_pi fun i => continuous_apply (moveIndex x (box r) i))
  have he (y) : F (movePattern 2 x (box r) y) = f y := by
    simp only [F, movePattern_apply]
  have hc : Continuous (signAverage betaChi ν D (move x (box r)) σ) :=
    continuous_curry _ (joint_signAverage _ _ _ _)
  have hi := Distance.move_integral hν x (hF.mul hc)
  simp only [Pi.mul_apply, he] at hi
  exact hi.trans (integral_even hν h σ hF)

theorem integral_test (hν : IsFreeBoundaryState betaChi ν)
    (h : move (o + x) (box r) ⊆ move o (box d))
    (σ : SpinConfiguration 2) (f : C(Pattern 2 (box r), ℝ)) :
    (∫ y, f y * (table ν r d o x (σ,y) - 1) ∂base ν (box r)) =
      response o d (test ν f) σ x := by
  have hc : Continuous fun y => table ν r d o x (σ,y) :=
    (Distance.continuous_table ν r d o x).comp (continuous_const.prodMk continuous_id)
  have hf : Continuous fun τ => symm f (shift (o + x) τ) :=
    (continuous_symm f).comp (continuous_shift (o + x))
  have hi : Continuous fun y => f y * table ν r d o x (σ,y) := f.continuous.mul hc
  simp only [mul_sub, mul_one, response, test]
  rw [integral_sub (hi.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  exact congrArg (· - ∫ y, f y ∂base ν (box r)) (integral_moving hν h σ f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
