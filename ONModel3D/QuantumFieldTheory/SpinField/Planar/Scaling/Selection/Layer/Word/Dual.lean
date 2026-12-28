module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Equilibrium
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Visibility

/-! Select the finite detector using only ordinary first variations on the stationary prediction tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Reference Meet Meet.Reading Meet.Posterior Meet.Coupling Meet.Resolvent
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Reading.Tests A E} {q : Letters A} {Q : Reading.Sample B q}

/-- Apply the dual transpose to the actual test coefficients, without
assuming an independent posterior on the signed-law space. -/
def dual (R : Transform V E) : Transform V (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip.compFormalMultilinearSeries R

theorem dual_apply (R : Transform V E) (k : ℕ) (v : Fin k → V)
    (d : E →L[ℝ] ℝ) (x : E) : dual R k v d x = d (R k v x) := rfl

theorem feedback_apply (R : Transform V E) (u : E →L[ℝ] ℝ) (v : V) (x : E) :
    feedback (dual R) u v x = u (R 1 (fun _ => v) x) := rfl

variable (p : Prediction Q Y) {R : Transform V p.Test}

theorem baseline_eq (h : R 0 0 = p.predict) : baseline (dual R) = p.posterior := by
  apply ContinuousLinearMap.ext
  intro d
  apply ContinuousLinearMap.ext
  intro x
  rw [baseline,dual_apply,h]
  rfl

theorem feedback_injective (I : X →L[ℝ] V)
    (h : ∀ x, (∀ S a, p.average (R 1 (fun _ => I x) (p.tests.word S a)) = 0) → x = 0) :
    Function.Injective ((feedback (dual R) p.average).comp I) := by
  intro x y hxy
  apply sub_eq_zero.mp
  refine h (x-y) (fun S a => ?_)
  have he := map_sub ((feedback (dual R) p.average).comp I) x y
  rw [hxy,sub_self] at he
  exact DFunLike.congr_fun he (p.tests.word S a)

theorem detector [FiniteDimensional ℝ X] {Λ : Reading.Exhaustion} {w : ℕ → ℝ}
    (h : Q.LayerNorm Λ w) (I : X →L[ℝ] V)
    (h₁ : ∀ v, R 1 v p.tests.one = 0)
    (hi : ∀ x, (∀ S a, p.average (R 1 (fun _ => I x) (p.tests.word S a)) = 0) → x = 0) :
    ∃ D : Detector A X, Separates I (feedback (dual R) p.average)
      (p.posterior.comp (remove p.tests.mass p.average)) (p.tests.cylinders.operator D) ∧
      ∀ x (d : p.Test →L[ℝ] ℝ), d p.tests.one = 0 →
        d = feedback (dual R) p.average (I x) + p.posterior d →
        D.eval (p.tests.cylinders.table d) = x := by
  refine p.detector h ?_ (feedback_injective p I hi)
  intro x
  rw [feedback_apply,h₁,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
