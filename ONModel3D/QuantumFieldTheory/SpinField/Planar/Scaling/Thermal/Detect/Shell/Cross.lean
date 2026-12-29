module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Uniform

/-! One mirror detects the free prediction along a sequence of rows. First
choose the width of the arms, then the accuracy of the six tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {n r : ℕ → ℕ} {X : ℕ → Observable} {ε : ℝ}

private theorem combine {A C x : ℝ} (ha : 0 < A) (hc : 0 < C) (he : 0 < ε)
    (hx : x ≤ C) :
    A * Real.sqrt (((ε / 3 / A)^2 / (A^19 * C)) * A^19 * x) + (ε / 3 / C) * x < ε := by
  have hs : Real.sqrt (((ε / 3 / A)^2 / (A^19 * C)) * A^19 * x) ≤ ε / 3 / A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left hx (by positivity :
      0 ≤ ((ε / 3 / A)^2 / (A^19 * C)) * A^19)).trans_eq ?_
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hs ha.le)
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ε / 3 / C))).trans_lt ?_
  rw [mul_comm A, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hc.ne']
  linarith

theorem vanishes (hν : ∀ j, Row (θ j) (μ j)) (hb : Current.BoundedTwist)
    (ht : Trial θ μ n r X) :
    Tendsto (fun j => prediction (θ j) (X j) (n j)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le (prediction_nonneg _ _),
    fun ε he => ?_⟩
  obtain ⟨C, hc, hC⟩ := trial_prediction ht
  have hδ : 0 < ε / 3 / C := by positivity
  obtain ⟨L, hL, hs⟩ := ((eventually_ge_atTop 256).and
    (Delete.eventual hb (by norm_num : (0 : ℝ) < 1/4) 108 hδ)).exists
  obtain ⟨A, hA⟩ := costs hb (2 * L)
  have ha := (hA (n := 0) (p := 5) le_rfl (Nat.zero_le _) (θ 0) inferInstance).positive
  have hd : 0 < (ε / 3 / A)^2 / (A^19 * C) := by positivity
  filter_upwards [hC, trial_size ht, ht.large.eventually (frame_eventually hL),
    ht.large.eventually hs, products hν hb ht hL hd] with j hj hr hf hcost hp
  have hw := hf.wide
  have ht' := hA (n := n j) (p := n j / L - 2) (by omega)
    (full_length (by omega) hw) (θ j) inferInstance
  have hx := (ht.support j).mono (Finset.coe_subset.mpr
    (Cut.box_subset (show r j ≤ scale (n j) - 1 by have := hr.1; omega)))
  exact (prediction_le hf ht' (hcost (θ j) inferInstance) hd.le (ht.continuous j) hx hp).trans_lt
    (combine ha hc he hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
