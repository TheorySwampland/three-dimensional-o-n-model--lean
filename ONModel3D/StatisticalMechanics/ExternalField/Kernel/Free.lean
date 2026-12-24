module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel

/-! Free finite regions in the field, extended by the field direction. All
local limits along the directed set of regions obey the Gibbs equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


variable {N : ℕ+} {β : ℝ} {e : Spin N} {h : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The field factor of the sites outside a smaller region is an exterior reading. -/
theorem fieldTilt_sdiff_fill (e : Spin N) (h : ℝ) (Λ Ω : Finset Site) (σ : SpinConfiguration N)
    (η : Pattern N Λ) : fieldTilt e h (Ω \ Λ) (fillRegion Λ σ η) = fieldTilt e h (Ω \ Λ) σ := by
  refine congrArg (fun t : ℝ => Real.exp (h * t)) (Finset.sum_congr rfl fun x hx => ?_)
  rw [show fillRegion Λ σ η x = σ x from dite_eq_right (Finset.mem_sdiff.mp hx).2]

theorem fieldTilt_sdiff_mul (e : Spin N) (h : ℝ) {Λ Ω : Finset Site} (hs : Λ ⊆ Ω)
    (σ : SpinConfiguration N) :
    fieldTilt e h (Ω \ Λ) σ * fieldTilt e h Λ σ = fieldTilt e h Ω σ := by
  change Real.exp _ * Real.exp _ = Real.exp _
  rw [← Real.exp_add, ← mul_add, Finset.sum_sdiff hs]

/-- The Gibbs equation inside a finite region with arbitrary boundary vectors. -/
theorem integral_fieldResample_volume (β : ℝ) (e : Spin N) (h : ℝ) {Λ Ω : Finset Site}
    (hs : neighborhood Λ ⊆ Ω) (b : Site → SpinSpace N) (σ : SpinConfiguration N)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(fieldVolume β e h Ω b σ).toMeasure) =
      ∫ τ, fieldResample β e h Λ F τ ∂(fieldVolume β e h Ω b σ).toMeasure := by
  refine integral_fieldResample_of_cancel (fun G => ?_) F
  let U := fieldTilt e h (Ω \ Λ)
  have hu (τ) : fieldTilt e (-h) Λ τ * fieldTilt e h Ω τ = U τ := by
    rw [← fieldTilt_sdiff_mul e h ((subset_neighborhood Λ).trans hs), mul_comm, mul_assoc,
      fieldTilt_mul_neg, mul_one]
  have hz := integral_resample_of_interior β hs b σ (G * U)
  simp only [resample_mul_exterior β Λ G U (fieldTilt_sdiff_fill e h Λ Ω),
    ContinuousMap.mul_apply] at hz
  have hd := integral_sub_continuous (volumeLaw β Ω b σ) (F := fun τ => G τ * U τ)
    (G := fun τ => resample β Λ G τ * U τ) (G.continuous.mul U.continuous)
    ((continuous_resample β Λ G).mul U.continuous)
  rw [fieldVolume, integral_tiltLaw]
  simp only [mul_assoc, hu, sub_mul]
  rw [hd, hz, sub_self, zero_div]

/-- The free law of a finite region, extended by the spin `e`. -/
def freeLaw (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) :
    ProbabilityMeasure (SpinConfiguration N) :=
  fieldVolume β e h Λ 0 fun _ => e

theorem integral_freeLaw (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂(freeLaw β e h Λ).toMeasure) =
      fieldExpectation β e h Λ 0 fun η => F (fillRegion Λ (fun _ => e) η) :=
  integral_fieldVolume _ _ _ _ _ _ _

theorem isFieldFreeLimit_iff :
    IsFieldFreeLimit β e h ν ↔ Tendsto (freeLaw β e h) atTop (𝓝 ν) := by
  rw [tendsto_iff_observe]
  simp only [integral_freeLaw]
  rfl

theorem fieldGibbs_of_free_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : ι → Finset Site}
    (hΩ : Tendsto Ω l atTop) (hu : Tendsto (fun i => freeLaw β e h (Ω i)) l (𝓝 ν)) :
    IsFieldGibbs β e h ν := by
  rw [isFieldGibbs_iff]
  intro Λ F
  have hl (G : C(SpinConfiguration N, ℝ)) :
      Tendsto (fun i => ∫ σ, G σ ∂(freeLaw β e h (Ω i)).toMeasure) l
        (𝓝 (∫ σ, G σ ∂ν.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto _).comp hu
  refine tendsto_nhds_unique (hl F) ((hl ⟨_, continuous_fieldResample β e h Λ F⟩).congr' ?_)
  filter_upwards [hΩ.eventually (eventually_ge_atTop (neighborhood Λ))] with i hi
  exact (integral_fieldResample_volume β e h hi _ _ F).symm

/-- Every cluster point along all finite regions is Gibbs in the field. -/
theorem fieldGibbs_of_free_cluster (hu : MapClusterPt ν atTop (freeLaw β e h)) :
    IsFieldGibbs β e h ν := by
  obtain ⟨U, hU, hu'⟩ := mapClusterPt_iff_ultrafilter.mp hu
  exact fieldGibbs_of_free_tendsto (Ω := id) hU hu'

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
