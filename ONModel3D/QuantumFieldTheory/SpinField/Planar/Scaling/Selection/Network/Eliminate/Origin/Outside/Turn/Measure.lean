module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Geometry
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Move
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate
import Mathlib.Tactic.FinCases

/-! The free critical law is preserved by the reflected coordinate exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics NonGaussian
open CenterPlane (observed)
open Stiffness.Markov (level mirror reindex reindex_symm)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem turn_preserving (hν : IsFreeBoundaryState betaChi ν) (h : ℕ) :
    MeasurePreserving (reindex (N := 2) (turn h)) ν.toMeasure ν.toMeasure := by
  let ε (i : Fin 3) : ℤ := if i = 0 then -1 else 1
  have hc := (NonGaussian.Threshold.reflected hν).1.cubic
    (Equiv.swap (0 : Fin 3) 2) ε (fun i => by unfold ε; split_ifs <;> simp)
  have ht := hc.comp (Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (h : ℤ)))
  convert ht using 1
  funext σ x
  change σ (turn h x) = σ (Pi.single 0 (h : ℤ) + signedPermutation (Equiv.swap 0 2) ε x)
  apply congrArg σ
  funext i
  fin_cases i <;> simp [turn_apply,signedPermutation,Equiv.swap_apply_def,ε,sub_eq_add_neg]

theorem turn_embedding (h : ℕ) : MeasurableEmbedding (reindex (N := 2) (turn h)) :=
  (reindex (turn h)).continuous.measurableEmbedding
    (Function.LeftInverse.injective (reindex_symm (turn h)))

theorem turn_measurable (h : ℕ) :
    Measurable[observed 2 (level 0 0),observed 2 (level 2 (h : ℤ))]
      (reindex (N := 2) (turn h)) :=
  Stiffness.Markov.measurable_reindex (turn_level h)

theorem turn_reflect (h : ℕ) (σ : SpinConfiguration 2) :
    reindex (turn h) (reindex (mirror 0 0) σ) =
      reindex (mirror 2 (h : ℤ)) (reindex (turn h) σ) := by
  funext y
  exact congrArg σ (turn_mirror h y)

theorem turn_condExp (hν : IsFreeBoundaryState betaChi ν) (h : ℕ)
    {F : SpinConfiguration 2 → ℝ} (hF : Integrable F ν.toMeasure) :
    ν.toMeasure[F ∘ reindex (turn h) | observed 2 (level 0 0)] =ᵐ[ν.toMeasure]
      (ν.toMeasure[F | observed 2 (level 2 (h : ℤ))]) ∘ reindex (turn h) :=
  Stiffness.Markov.condExp_reindex (turn h) (turn_preserving hν h) (turn_level h) hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
