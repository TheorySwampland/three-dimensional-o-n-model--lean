module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Response
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.FieldSimp

/-! An arbitrary positive unit can be frozen at the observation time.
The derivative involves no difference of these units, even when the
unit is chosen from a box with an integer side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Filter MeasureTheory
open FirstZero.Ball (RealWord)
open Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : Spacing} {t : ℝ}

def variance (μ : FieldLaw 2) (p : RealTest) : ℝ :=
  RealWord μ (fun _ => 0) (fun _ : Fin 2 => p)

/-- The two legs of the reference probe give the same term. -/
theorem variation_pair (μ : FieldLaw 2) (p : RealTest) :
    variation μ (fun _ => 0) (fun _ : Fin 2 => p) = 2 * rate μ p := by
  simp [variation, rate, RealWord, mixedMoment, Fin.prod_univ_two, Fin.sum_univ_two,
    Function.update_apply, two_mul, mul_comm]

theorem variance_law (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (z : Spacing → Spacing) (p : RealTest) (a : Spacing) :
    variance (law ν S z a) p = ((z a).val * probeNorm ν S p a) ^ 2 := by
  simpa only [variance, RealWord, mixedMoment, Fin.prod_const] using! second_law ν hS z p a

/-- Response relative to a reference pair, before division by the
normalizing power. The same frozen unit occurs in all four terms. -/
def relative (i : Separate.Test) (p : RealTest) (μ : FieldLaw 2) : ℝ :=
  variation μ i.l i.f - (i.n * Separate.read i μ / (2 * variance μ p)) *
    variation μ (fun _ => 0) (fun _ : Fin 2 => p)

theorem variation_map (μ : FieldLaw 2) (c : ℝ) {n : ℕ} (l : Fin n → Fin 2)
    (f : Fin n → RealTest) :
    variation (μ.map (fun ω => c • ω)) l f = c ^ n * variation μ l f := by
  simp only [variation, RealWord, mixedMoment_map_smul, Finset.mul_sum]

theorem relative_law (hS : IsRawField S) (ha : 0 < probeNorm ν S p a)
    (z : Spacing → Spacing) (i : Separate.Test) :
    relative i p (law ν S z a) =
      ((z a).val * probeNorm ν S p a) ^ i.n * response i p (law ν S (probeUnit ν S p) a) := by
  rw [relative, variation_pair, variance_law ν hS, law_change_probe ν hS z ha, variation_map]
  have hr (μ : FieldLaw 2) (c : ℝ) :
      rate (μ.map (fun ω => c • ω)) p = c ^ 2 * rate μ p :=
    mixedMoment_map_smul μ c (fun j : Fin 2 => componentTest 0 (![p, generator p] j))
  rw [hr]
  simp only [response, Separate.read, RealWord, mixedMoment_map_smul]
  generalize hc : (z a).val * probeNorm ν S p a = c
  have hp : 0 < c := hc ▸ mul_pos (z a).property ha
  field_simp

/-- The reference subtraction is exact at finite spacing. -/
theorem hasDerivAt_frozen (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t))
    (z : Spacing → Spacing) (i : Separate.Test) :
    HasDerivAt (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
      (relative i p (law ν S z (spacing t)) /
        ((z (spacing t)).val * probeNorm ν S p (spacing t)) ^ i.n) t := by
  rw [relative_law hS ht, mul_div_cancel_left₀ _ (pow_ne_zero _
    (mul_pos (z (spacing t)).property ht).ne')]
  exact hasDerivAt_read hS ht i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
