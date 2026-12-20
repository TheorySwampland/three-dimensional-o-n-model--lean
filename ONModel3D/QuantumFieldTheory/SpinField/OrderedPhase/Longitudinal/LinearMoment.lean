module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.MomentWard
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp

/-! Linear functional form of the moment identity in longitudinal-zero/proof.md,
lines 128–140. The extension represents the mean only on continuous readings.
This suffices for all the polynomial expressions on the sphere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β : ℝ} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}

theorem exists_axisMean_extension (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ∃ E : (Spin N → ℝ) →ₗ[ℝ] ℝ, ∀ F, Continuous F → E F = axisMean ν F := by
  let L : C(Spin N, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => axisMean ν F
      map_add' := fun F G => axisMean_add ν F.continuous G.continuous
      map_smul' := fun c F => axisMean_smul ν F c }
  have hz (F : C(Spin N, ℝ)) (hF : ContinuousMap.coeFnLinearMap ℝ F = 0) : L F = 0 := by
    have he : F = 0 := ContinuousMap.ext fun s => congrFun hF s
    rw [he, map_zero]
  obtain ⟨T, hT⟩ := exists_waveMap (ContinuousMap.coeFnLinearMap ℝ) L hz
  exact ⟨T, fun F hF => hT ⟨F, hF⟩⟩

theorem HasWave.linear_moment_ward (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (hE : ∀ F, Continuous F → E F = axisMean ν F) (c d : ℝ) (hd : 0 < d) (γ : ℝ)
    (hγ : companionMap ν W (degree_observedAxis x y c d).isPolynomial.continuous
      (degree_otherAxis x y c d).isPolynomial.continuous =
        γ • signalMap W (observedAxis x y c d)) (k : Fin 4) :
    let U := c • axisValue x + d • axisValue y
    let V := d • axisValue x - c • axisValue y
    (-E (U ^ (k.val + 1))) + (k.val : ℝ) * E (V^2 * U ^ (k.val - 1)) +
        (c/d) * E (V * U ^ k.val) =
      γ * ((k.val : ℝ) * E (V * U ^ (k.val - 1))) := by
  let U := observedAxis x y c d
  let V := otherAxis x y c d
  have hU : Continuous U := (degree_observedAxis x y c d).isPolynomial.continuous
  have hV : Continuous V := (degree_otherAxis x y c d).isPolynomial.continuous
  have hr : readingRatio ν V (U ^ k.val) * axisMean ν U =
      (c/d) * axisMean ν (V * U ^ k.val) := by
    unfold readingRatio V U
    rw [axisMean_companion hν hxy, axisMean_observed hν hxy]
    field_simp
  change (-E (U ^ (k.val + 1))) + (k.val : ℝ) * E (V^2 * U ^ (k.val - 1)) +
    (c/d) * E (V * U ^ k.val) = γ * ((k.val : ℝ) * E (V * U ^ (k.val - 1)))
  rw [hE _ (hU.pow (k.val + 1)), hE _ ((hV.pow 2).mul (hU.pow (k.val - 1))),
    hE _ (hV.mul (hU.pow k.val)), hE _ (hV.mul (hU.pow (k.val - 1))), ← hr]
  exact hw.moment_ward hν hN hβ hxy c d γ hγ k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
