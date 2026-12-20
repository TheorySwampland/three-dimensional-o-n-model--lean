module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Generator
public import NonzeroQFT.InsertionSpectrumCutoff

/-! The spectral windows of the doubled generator are nested orthogonal
projections. Their strong limit on the whole Hilbert space is the
identity, independently of the domain of the generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set MeasureTheory Filter Hilbert6.Spectral Hilbert6.Spectral.Unbounded
open scoped Topology InnerProductSpace

namespace AngleGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

def band (m : ℕ) : Set ℝ := {s | |s| ≤ (m:ℝ)}

theorem band_measurable (m : ℕ) : MeasurableSet (band m) :=
  measurableSet_le continuous_abs.measurable measurable_const

theorem band_mono : Monotone band :=
  fun m _ h x h' => (show |x| ≤ (m:ℝ) from h').trans (Nat.cast_le.mpr h)

theorem band_union : ⋃ m, band m = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n,hn.le⟩

variable (hA : IsSelfAdjoint A)

def project (m : ℕ) : H →L[ℂ] H := Unbounded.spectralMeasure hA (band m)

theorem project_star (m : ℕ) : IsStarProjection (project hA m) :=
  (Unbounded.spectralMeasure hA).isStarProjection_apply _

theorem project_le (m : ℕ) (v : H) : ‖project hA m v‖ ≤ ‖v‖ :=
  norm_apply_le_of_isStarProjection (project_star hA m) v

theorem project_nested {m n : ℕ} (hmn : m ≤ n) (v : H) :
    project hA m (project hA n v) = project hA m v := by
  change (project hA m * project hA n) v = _
  unfold project
  rw [← ProjectionValuedMeasure.apply_inter _ (band_measurable _) (band_measurable _),
    inter_eq_left.mpr (band_mono hmn)]

theorem project_diff_sq (m : ℕ) (v : H) :
    ‖v - project hA m v‖^2 = ‖v‖^2 - ‖project hA m v‖^2 := by
  let P := project hA m
  have he : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (project_star hA m).isSelfAdjoint
  have hinner : ⟪v,P v⟫_ℂ = ⟪P v,P v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,he]
    rw [← ContinuousLinearMap.adjoint_inner_left P v (P v),he,
      show P (P v) = P v from project_nested hA (le_refl m) v]
  change ‖v - P v‖^2 = ‖v‖^2 - ‖P v‖^2
  rw [norm_sub_sq (𝕜 := ℂ),hinner,inner_self_eq_norm_sq]
  ring

theorem project_limit (v : H) : Tendsto (fun m => project hA m v) atTop (𝓝 v) := by
  let μ := Unbounded.spectralMeasure hA
  have ha := tendsto_measure_iUnion_atTop (μ := μ.assoc v) band_mono
  rw [band_union,assoc_univ_eq] at ha
  have hb : Tendsto (fun m => ‖project hA m v‖^2) atTop (𝓝 (‖v‖^2)) := by
    simpa only [project,μ,Function.comp_def,assoc_apply_eq_norm_sq (Unbounded.spectralMeasure hA) v (band_measurable _),
      ENNReal.toReal_ofReal (sq_nonneg _)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ha
  have hc : Tendsto (fun m => ‖v - project hA m v‖^2) atTop (𝓝 0) := by
    simp_rw [project_diff_sq]
    have ht : Tendsto (fun m => ‖v‖^2 - ‖project hA m v‖^2) atTop (𝓝 (‖v‖^2 - ‖v‖^2)) :=
      tendsto_const_nhds.sub hb
    rw [sub_self] at ht
    exact ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,norm_sub_rev (project hA _ v) v]
    using hc.sqrt

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
