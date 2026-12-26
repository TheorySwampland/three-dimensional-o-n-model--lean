module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Upper
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Lower
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Radius

/-! Uniform bounds on the law of the total of the two squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory PhaseDiagram Metric Set
open Moderate.Coupling (Distinct both both_nonneg both_le_one)
open QuantumFieldTheory.SpinField.Critical.Charge (Residual Transverse)
open Decay.Duration.Cut (scale)

variable {N : ℕ+}

/-- One constant suffices for every choice of the four axes. -/
theorem radius_bound (hN : 6 ≤ N.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b c d : Fin N}, Distinct a b c d →
      Radius (sphereLaw N) (both a b c d) N.val C := by
  let A (e f : Fin N) := (scale e f).toReal * 2 ^ Fintype.card (Residual e f)
  have hn (e f) : 0 ≤ A e f := by unfold A; positivity
  have hz (e : Fin N) : 0 ≤ ∑ f, A e f := Finset.sum_nonneg fun _ _ => hn _ _
  refine ⟨1 + ∑ e, ∑ f, A e f, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun e _ => hz e), fun {a b c d} h => ?_⟩
  obtain ⟨e, f, S, hef, hS, hs⟩ := exists_projection hN h
  refine ⟨?_, fun x => ⟨both_nonneg _, both_le_one h _⟩, ae_both_pos h, ?_, ?_⟩
  · have he : both a b c d = (Moderate.Coupling.total a b c d) ∘ Subtype.val :=
      funext fun σ => (Moderate.Coupling.total_eq σ).symm
    rw [he]
    exact Moderate.Coupling.continuous_total.comp continuous_subtypeVal
  · intro t ht
    change (sphereLaw N).real (both a b c d ⁻¹' Iic t) ≤ _
    rw [measure_projection hef hs measurableSet_Iic]
    refine (mul_le_mul_of_nonneg_left (selected_volume_le hS ht) ENNReal.toReal_nonneg).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (Finset.single_le_sum (f := A e) (fun j _ => hn _ j) (Finset.mem_univ f)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, A i j) (fun i _ => hz i)
        (Finset.mem_univ e)).trans (le_add_of_nonneg_left zero_le_one))
  · intro u hu r hr hr'
    let B : Set ℝ := {y | r / 8 ≤ y ∧ |y-u| ≤ r}
    have hB : MeasurableSet B := (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le (measurable_id.sub measurable_const).abs measurable_const)
    change _ ≤ (sphereLaw N).real (both a b c d ⁻¹' B)
    rw [measure_projection hef hs hB]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (selected_volume_ge hS hu hr hr') ENNReal.toReal_nonneg)
    have hv : (volume.real (closedBall (0 : Transverse e f) 1)) ≠ 0 :=
      (ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne).ne'
    rw [scale, ENNReal.toReal_inv, ← measureReal_def, mul_left_comm, inv_mul_cancel₀ hv, mul_one]
    apply pow_le_pow_of_le_one (by positivity) (by linarith)
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
