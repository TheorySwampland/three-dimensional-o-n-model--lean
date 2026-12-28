module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# Single-mirror detection on the complete free shell

First choose the width of the short arms to make the deletion of
the sides negligible. At that fixed width choose the required accuracy
of the six separate tests. The bound is valid on every subsequence of
integer radii tending to infinity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {n r : ℕ → ℕ} {X : ℕ → Observable} {L M : ℕ} {d ε : ℝ}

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

theorem vanishes (hν : IsFreeBoundaryState betaChi ν) (hb : Current.BoundedTwist)
    (ht : Trial ν n r X) :
    Tendsto (fun j => prediction (X j) (n j)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le (prediction_nonneg _ _),
    fun ε he => ?_⟩
  obtain ⟨C, hc, hC⟩ := trial_prediction ht
  have hδ : 0 < ε / 3 / C := by positivity
  obtain ⟨L, hL, hs⟩ := ((eventually_ge_atTop 256).and
    (Delete.eventual hb (by norm_num : (0 : ℝ) < 1/4) 108 hδ)).exists
  obtain ⟨A, hA⟩ := costs hb (2 * L)
  have ha := (hA (n := 0) (p := 5) le_rfl (Nat.zero_le _)).positive
  have hd : 0 < (ε / 3 / A)^2 / (A^19 * C) := by positivity
  filter_upwards [hC, trial_size ht, ht.large.eventually (frame_eventually hL),
    ht.large.eventually hs, products hν hb ht hL hd] with j hj hr hf hcost hp
  have hw := hf.wide
  have ht' := hA (n := n j) (p := n j / L - 2) (by omega)
    (full_length (by omega) hw)
  have hx := (ht.support j).mono (Finset.coe_subset.mpr
    (Cut.box_subset (show r j ≤ scale (n j) - 1 by have := hr.1; omega)))
  exact (hf.prediction_le ht' hcost hd.le (ht.continuous j) hx hp).trans_lt
    (combine ha hc he hj)

end Cross

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- One family of parallel lattice mirrors detects the full free prediction. -/
theorem detects (hν : IsFreeBoundaryState betaChi ν) (hb : Current.BoundedTwist) :
    Detects ν :=
  detects_of_trial hν fun h => Cross.vanishes hν hb h

/-- Arbitrary nonnegative powers pass from the single mirror to the
free prediction at every sufficiently large initial scale. -/
theorem transfers (hν : IsFreeBoundaryState betaChi ν) (hb : Current.BoundedTwist)
    {p : ℝ} (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧ Transfers ν p C :=
  (detects hν hb).transfers (predictionComparison hb) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
