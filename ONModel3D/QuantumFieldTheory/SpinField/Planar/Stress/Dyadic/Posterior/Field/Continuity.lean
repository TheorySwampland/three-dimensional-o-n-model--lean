module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Window

/-! The noise-averaged measurement is continuous in the unperturbed signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

open Mesh.Grid

variable {I : Type} [Fintype I] {c B : ℝ}
    {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}

theorem continuous_meanMixed (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Continuous (meanMixed ν S V n i b) := by
  have hm := continuous_mixed (ν := ν) (S := S) (V := V)
    (fun k => (hS k).window hc hB) (fun k a j => (hV k a j).window hc hB) n i b
  have ht : Continuous (twelfth (J := I × Fin 2)) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).pow 12
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let C := mixedCost c B ^ 2 * (5 * dimension I) ^ 6
  have hC : 0 ≤ C := by unfold C; positivity
  let A (ξ : I × Fin 2 → ℝ) := 1 + C * (1 + (twelfth x + 1) + twelfth ξ)
  have hi : Integrable A (noise I) :=
    (integrable_const _).add (((integrable_const _).add (noise_integral I).1).const_mul _)
  unfold meanMixed
  refine continuousAt_of_dominated (bound := A) (.of_forall fun z =>
    (hm.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_ hi
    (.of_forall fun ξ => (hm.comp (continuous_id.add continuous_const)).continuousAt)
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (lt_add_one (twelfth x)))]
    with z hz
  refine .of_forall fun ξ => ?_
  rw [Real.norm_eq_abs]
  let w := mixed ν S V (z + ξ) n i b
  have hu : |w| ≤ 1 + w ^ 2 := by nlinarith [sq_abs w, sq_nonneg (|w| - 1)]
  exact hu.trans (add_le_add_right ((mixed_sq_noise hc hB hS hV n i b z ξ).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right (show twelfth z < twelfth x + 1 from hz).le _) _) hC)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
