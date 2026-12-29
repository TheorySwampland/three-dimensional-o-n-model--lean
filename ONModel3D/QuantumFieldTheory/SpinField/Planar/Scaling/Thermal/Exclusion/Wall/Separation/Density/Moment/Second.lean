module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Tight

/-! Pointwise second moment convergence gives the required spatial
tightness for any filter of finite-dimensional probability readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

def energy (x : Fin k → ℝ) := ∑ j, x j ^ 2

theorem inside_energy {x : Fin k → ℝ} {R : ℝ} (h : energy x ≤ R) :
    x ∈ Metric.closedBall 0 (Real.sqrt R) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans h

theorem bounded_of_seconds
    (hi : ∀ i j, Integrable (fun x : Fin k → ℝ => x j ^ 2) (P i).toMeasure)
    (h : ∀ j, ∃ a : ℝ, Tendsto (fun i => ∫ x, x j ^ 2 ∂(P i).toMeasure) l (𝓝 a)) :
    BoundedTail l P := by
  choose a ha using h
  let b := ∑ j, a j
  have ht : Tendsto (fun i => ∫ x, energy x ∂(P i).toMeasure) l (𝓝 b) := by
    simp only [energy,integral_finsetSum _ (fun j _ => hi _ j)]
    exact tendsto_finsetSum _ fun j _ => ha j
  intro ε he
  let R := (|b|+1)/ε
  have hr : 0 < R := by unfold R; positivity
  refine ⟨Metric.closedBall 0 (Real.sqrt R),isCompact_closedBall _ _,?_⟩
  filter_upwards [ht.eventually_lt_const ((le_abs_self b).trans_lt (lt_add_one _))] with i h₁
  have hu : Integrable energy (P i).toMeasure := integrable_finsetSum _ fun j _ => hi i j
  have hv := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x => Finset.sum_nonneg (fun j _ => sq_nonneg (x j))) hu R
  have h₂ : (P i).toMeasure.real {x | R ≤ energy x} < ε := by
    apply lt_of_mul_lt_mul_left _ hr.le
    exact (hv.trans_lt h₁).trans_eq (div_mul_cancel₀ _ he.ne').symm
  exact lt_of_le_of_lt (measureReal_mono (fun x hx =>
    le_of_not_gt fun h => hx (inside_energy h.le))) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
