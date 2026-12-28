module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.SignalMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field

/-!
# Integrability of the near and far averages at a fixed mesh

The design is measurable jointly with the hidden spin sample. A fixed
mesh has bounded signals on every choice of the public heights, and the
twelfth-moment estimate bounds the Gaussian average. The resulting
dominating constant may depend on the mesh and the cutoff.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open MeasureTheory Filter NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Fixed.Construction Fixed.Construction.Mesh Fixed.Construction.Posterior

variable {ν : Grid.Law} {W : Grid.Window} {k ℓ n : ℕ} {d L M : ℝ}

/-- Joint measurability before averaging over the spin configuration. -/
theorem measurable_value {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {T : Ω → Grid.Table I} (h : Grid.MeasurablePlan M T) (ν : Grid.Law)
    (i : Fin n → I) (b : Fin n → Axis) :
    Measurable (fun p : Ω × SpinConfiguration 2 => value ν (T p.1) n i b p.2) := by
  let U := (Ω × SpinConfiguration 2) × (I × Fin 2 → ℝ)
  let g : U → Ω := fun p => p.1.1
  let y : U → I × Fin 2 → ℝ := fun p => Grid.report (T (g p)) p.1.2 p.2
  have hy (u) : Measurable (fun p => y p u) :=
    ((h.signal u).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
  have ht : Grid.MeasurablePlan M (T ∘ g) := h.comp (measurable_fst.comp measurable_fst)
  have hf := measurable_mixed_with ν (S := fun p => (T (g p)).signal)
    (V := fun p => (T (g p)).velocity) (y := y) ht.signal ht.velocity hy n i b
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := Grid.noise I)).measurable

/-- The expectation over the private Gaussian noise is integrable jointly
in the public height field and the original spin sample. -/
theorem integrable_value (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ (ℓ:ℝ)) (hM : 1 ≤ M)
    (x : Point 2) (g : SpinGroup 3) (i : Fin n → Grid.Net.Index k M) (b : Fin n → Axis) :
    Integrable (fun p : Height.Label × SpinConfiguration 2 =>
      value ν (row W ν k d ℓ M x g p.1) n i b p.2)
      (Height.law.toMeasure.prod ν.toMeasure) := by
  let I := Grid.Net.Index k M
  let T := row W ν k d ℓ M x g
  have ht : Grid.MeasurablePlan M T :=
    (Grid.Net.measurable_table W ν (Grid.heights k d) k ℓ M).comp
      (g := fun η : Height.Label => (x,g,η))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨C,hC⟩ := (Grid.Net.valid_plan W (Grid.heights k d) hν hk hℓ hM).bounded
  let c := Signal.rate (Grid.Net.variancePrice W k)
  let B := max 2 (Grid.Net.variancePrice W k)
  have hc : 0 < c := Signal.rate_pos _
  have hB : 1 ≤ B := one_le_two.trans (le_max_left _ _)
  let R := mixedCost c B ^ 2 * (5 * Grid.dimension I) ^ 6 *
    (1 + Fintype.card (I × Fin 2) * C ^ 12 + Fintype.card (I × Fin 2) * Grid.noiseMoment)
  refine Integrable.of_bound (measurable_value ht ν i b).aestronglyMeasurable
    (Real.sqrt R) (.of_forall ?_)
  rintro ⟨η,σ⟩
  have hr := Grid.Net.regular_table W (Grid.heights k d) hν hk hℓ M (x,g,η)
  have hu : ∀ u, |(T η).signal u σ| ≤ C := fun u => hC (x,g,η) u σ
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ((meanMixed_sq hc hB (hr.signal ν (.inl rfl))
    hr.velocity n i b (fun u => (T η).signal u σ)).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (Grid.twelfth_le hu)) le_rfl) (by positivity)

theorem integrable_close (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ (ℓ:ℝ)) (hL : 1 ≤ L) (hle : L ≤ M)
    (x : Point 2) (g : SpinGroup 3) (i : Fin n → Grid.Net.Index k L) (b : Fin n → Axis) :
    Integrable (fun η => ∫ σ,
      |value ν (row W ν k d ℓ M x g η) n (Grid.Net.includeIndex k hle ∘ i) b σ -
        value ν (row W ν k d ℓ L x g η) n i b σ| ∂ν.toMeasure) Height.law.toMeasure :=
  ((integrable_value (W := W) (d := d) hν hk hℓ (hL.trans hle)
    x g (Grid.Net.includeIndex k hle ∘ i) b).sub
      (integrable_value (W := W) (d := d) hν hk hℓ hL x g i b)).abs.integral_prod_left

theorem integrable_tail (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ (ℓ:ℝ)) (hM : 1 ≤ M)
    (x : Point 2) (g : SpinGroup 3) (i : Fin n → Grid.Net.Index k M) (b : Fin n → Axis) :
    Integrable (fun η => ∫ σ, |value ν (row W ν k d ℓ M x g η) n i b σ| ∂ν.toMeasure)
      Height.law.toMeasure :=
  (integrable_value (W := W) (d := d) hν hk hℓ hM x g i b).abs.integral_prod_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
