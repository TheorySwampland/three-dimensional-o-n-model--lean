module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import UniqueCFT.Field.MomentDeterminationBound

/-! A linear projection of finitely many field readings is one field
reading. The exponential bound for a compact vector test makes its
moment series determine this projection of the joint law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector

open FirstZero MeasureTheory QFTInfra.Foundation

variable {μ : FieldLaw 2} {n : ℕ}

theorem sum_supported {D : Set (Point 2)} {f : Fin n → SpinTest 2}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hs : ∀ i, tsupport ⇑(f i) ⊆ D)
    (a : Fin n → ℝ) (s : Finset (Fin n)) :
    HasCompactSupport ⇑(∑ i ∈ s, a i • f i) ∧ tsupport ⇑(∑ i ∈ s, a i • f i) ⊆ D := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨HasCompactSupport.zero, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨((hf i).smul_left (f := fun _ => a i)).add ih.1, ?_⟩
    exact (tsupport_add ⇑(a i • f i) ⇑(∑ j ∈ s, a j • f j)).trans
      (Set.union_subset ((tsupport_smul_subset_right (fun _ => a i) ⇑(f i)).trans (hs i)) ih.2)

private theorem projection (L : StrongDual ℝ (Fin n → ℝ)) (f : Fin n → SpinTest 2)
    (ω : Field 2) :
    L (fun i => ω (f i)) = ω (∑ i, L (Pi.single i 1) • f i) := by
  rw [← L.sum_comp_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (Pi.single i (ω (f i))) = ω (L (Pi.single i 1) • f i)
  have h : Pi.single i (ω (f i)) = ω (f i) • (Pi.single i 1 : Fin n → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

private theorem characteristic (hm : RegularLaw μ) (f : Fin n → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (L : StrongDual ℝ (Fin n → ℝ)) :
    HasSum (fun k : ℕ =>
      (∫ ω, (ω (∑ i, L (Pi.single i 1) • f i)) ^ k ∂μ.toMeasure : ℝ) *
        Complex.I ^ k / (k.factorial : ℂ))
      (charFunDual (μ.toMeasure.map (fun ω i => ω (f i))) L) := by
  have hx : Measurable (fun (ω : Field 2) i => ω (f i)) :=
    Measurable.of_eval fun i => (continuous_eval_const (f i)).measurable
  rw [charFunDual_apply, integral_map hx.aemeasurable (by fun_prop)]
  simp_rw [projection]
  apply UniqueCFT.hasSum_characteristic_of_integrable_exp_abs
    (continuous_eval_const _).measurable
  have hs := (sum_supported hf (fun _ => Set.subset_univ _) (fun i => L (Pi.single i 1))
    Finset.univ).1
  simpa only [one_mul] using Identify.integrable_eval hm _ hs 1

/-- It suffices to compare the powers of corresponding linear combinations.
No joint exponential bound on an approximating sequence is needed. -/
theorem map_eq_of_power_eq (hm : RegularLaw μ) (f g : Fin n → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i, HasCompactSupport ⇑(g i))
    (he : ∀ (a : Fin n → ℝ) (k : ℕ),
      (∫ ω, (ω (∑ i, a i • f i)) ^ k ∂μ.toMeasure) =
        ∫ ω, (ω (∑ i, a i • g i)) ^ k ∂μ.toMeasure) :
    μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i)) := by
  apply Measure.ext_of_charFunDual
  funext L
  exact (characteristic hm f hf L).unique
    ((characteristic hm g hg L).congr_fun fun k => by rw [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector
