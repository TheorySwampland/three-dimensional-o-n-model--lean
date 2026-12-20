module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Background

/-! Site-dependent concave potentials on a residual coordinate give admissible
charge weights. Their background law is the exponential tilt of the torus law
by the sum of the potentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {N : ℕ+} {i j : Fin N} {T : Type}

def axisWeight (u : Residual i j) (V : T → ℝ → ℝ) (a : T) (y : Transverse i j) : ℝ :=
  Real.exp (V a (y u))

theorem admissible_axisWeight (u : Residual i j) (V : T → ℝ → ℝ)
    (hv : ∀ a, Continuous (V a)) (hc : ∀ a, ConcaveOn ℝ (Set.Icc (-1) 1) (V a)) :
    IsChargeWeight i j (axisWeight u V) := by
  refine ⟨fun a => ((hv a).comp (EuclideanSpace.proj u).continuous).rexp.continuousOn,
    fun _ _ _ => Real.exp_pos _, fun a => ?_⟩
  simp only [axisWeight, Real.log_exp]
  refine ((hc a).comp_linearMap (EuclideanSpace.proj u).toLinearMap).subset
    (fun y hy => ?_) (convex_closedBall _ _)
  change y u ∈ Set.Icc (-1 : ℝ) 1
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le y u).trans hy

variable [AddCommGroup T] [Fintype T]

theorem chargeWeight_axisWeight (β : ℝ) (π : Site →+ T) (u : Residual i j)
    (V : T → ℝ → ℝ) (η : T → Spin N) :
    chargeWeight β π i j (axisWeight u V) η =
      torusWeight β π η * Real.exp (∑ a, V a ((η a).val u.val)) := by
  simp only [chargeWeight, axisWeight, spinProj_apply, Real.exp_sum]

theorem backgroundLaw_axisWeight (β : ℝ) (π : Site →+ T) (u : Residual i j)
    (V : T → ℝ → ℝ) (hv : ∀ a, Continuous (V a))
    (hc : ∀ a, ConcaveOn ℝ (Set.Icc (-1) 1) (V a)) :
    (backgroundLaw β π (admissible_axisWeight u V hv hc)).toMeasure =
      (torusLaw N β π).toMeasure.tilted (fun η => ∑ a, V a ((η a).val u.val)) := by
  have ht : (torusLaw N β π).toMeasure =
      (spinProduct N T).tilted (fun η => β * torusEnergy π η) := rfl
  rw [ht, tilted_tilted (f := fun η => β * torusEnergy π η) (integrable_torusWeight N β π)]
  change (spinProduct N T).tilted (fun η => Real.log (chargeWeight β π i j (axisWeight u V) η)) = _
  apply tilted_congr
  filter_upwards with η
  rw [Pi.add_apply, chargeWeight_axisWeight, torusWeight, ← Real.exp_add, Real.log_exp]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
