module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Discrete
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Digit

/-! Complementing the leading digits leaves every finite support unchanged, and preserves discrete preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Loop.Time

open MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light.Plane (family FiniteReading Discrete)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

def reading (T : operators (family ν)) : operators (family ν) :=
  ⟨fun i => (rows hν).val i * T.val i * (rows hν).val i, by
    obtain ⟨K, hK⟩ := T.property
    refine ⟨K, fun i => ?_⟩
    let A := (rows hν).val i
    have hA : ‖A‖ ≤ 1 := row_bound hν
    exact (norm_mul_le (A * T.val i) A).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hA).trans
        ((norm_mul_le A (T.val i)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (hK i))))⟩

theorem reading_finite {t : ℕ → ℝ} {T : operators (family ν)} (hT : FiniteReading hν t T) :
    FiniteReading hν t (reading hν T) := by
  obtain ⟨R, K, hR, hK, hs⟩ := hT
  refine ⟨R, K, hR, hK, fun i => ?_⟩
  obtain ⟨B, hB, hfixed⟩ := hs i
  exact ⟨B,hB,fixed_digit hν hfixed⟩

private theorem ride_insert (T : operators (family ν)) (ξ : sections (family ν)) :
    ride hν (act T ξ) = act (reading hν T) (ride hν ξ) := by
  apply Subtype.ext
  funext i
  change unitary hν (T.val i (ξ.val i)) =
    unitary hν (T.val i (unitary hν (unitary hν (ξ.val i))))
  rw [twice]

theorem ride_discrete {t : ℕ → ℝ} {ξ : sections (family ν)} (hξ : Discrete hν t ξ) :
    Discrete hν t (ride hν ξ) := by
  induction hξ with
  | vacuum =>
    rw [ride_vacuum]
    exact .vacuum
  | delay _ hs ih =>
    rw [ride_heat]
    exact .delay ih hs
  | insert _ hs hT ih =>
    rw [ride_heat, ride_insert]
    exact .insert ih hs (reading_finite hν hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
end
