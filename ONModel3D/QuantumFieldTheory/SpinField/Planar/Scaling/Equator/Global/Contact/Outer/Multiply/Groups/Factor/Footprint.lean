module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Completion

/-! Each rectangle germ in an open window is in its completed magnetic footprint.
The proof uses strong recovery of the event on an interior lattice observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Set
open Plane.Bridge (Config)
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (sampledInformation compact_rectangle inside_le)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J patchGerm completed completed_J completed_le exists_open_inside)
open Recovery.Plane.Local (rectangle)
open Recovery.Strong.Mesh (field)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq measurable_clip)
open scoped Topology

/-- Every rectangle event in the smaller window is measurable in the completed
footprint of its open enlargement. No uniform margin for the smaller window is required. -/
theorem rectangleRecord_le_footprint {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure Config} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hi : Expands r)
    {U E : Set ℂ} (hUE : U ⊆ E) (hE : IsOpen E) :
    rectangleRecord μ U ≤ J μ E := by
  classical
  refine iSup_le fun u => iSup_le fun v => iSup_le fun ⟨hre,him,hUV⟩ => ?_
  intro A hA
  obtain ⟨V,hoV,hcV,hKV,hVE⟩ := exists_open_inside (compact_rectangle u v) hE (hUV.trans hUE)
  have hAV : MeasurableSet[rectangleRecord μ V] A := patch_le_rectangleRecord hre him hKV _ hA
  have hAm : MeasurableSet A := completed_le μ _ A hA
  let f : Field 2 → ℝ := A.indicator fun _ => 1
  have hfm : Measurable[rectangleRecord μ V] f := measurable_const.indicator hAV
  have hfB (φ : Field 2) : 0 ≤ f φ ∧ f φ ≤ 1 := by
    by_cases hφ : φ ∈ A <;> simp [f,hφ]
  have hf : MemLp f 2 μ.toMeasure := mem_unit (hfm.mono (rectangleRecord_le μ V) le_rfl) hfB
  obtain ⟨Q,hQ,hSq⟩ := rectangleRecord_square r hi hoV hfm hf
  let P (n : ℕ) := clip ∘ Q n
  have hPm (n : ℕ) : Measurable[sampledInformation (a n) V] (P n) := measurable_clip.comp (hQ n)
  have hPi (n : ℕ) : MemLp (P n ∘ π n) 2 ρ := mem_unit
    (((hPm n).mono (Recovery.Cell.information_le _) le_rfl).comp (r.mesh n).measurable)
    fun _ => ⟨clip_nonneg _,clip_le_one _⟩
  have hlip : LipschitzWith 1 clip := (LipschitzWith.id.const_min (1 : ℝ)).const_max 0
  have hclip : Tendsto (fun n => ∫ ξ, (P n (π n ξ) - f (g ξ))^2 ∂ρ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hSq.limit
    refine integral_mono ((hPi n).sub hSq.fixed).integrable_sq
      (((hSq.varying n).sub hSq.fixed).integrable_sq) fun ξ => sq_le_sq.mpr ?_
    simpa only [P,Function.comp_apply,Pi.sub_apply,Real.dist_eq,NNReal.coe_one,one_mul,
      clip_eq (hfB (g ξ)).1 (hfB (g ξ)).2] using hlip.dist_le_mul (Q n (π n ξ)) (f (g ξ))
  let x := hf.toLp f
  let U₀ := Ultrafilter.of (atTop : Filter ℕ)
  have hU₀ : (U₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hStrong : Tendsto (fun n => ∫ ξ, (P n (π n ξ) - x (g ξ))^2 ∂ρ) U₀ (𝓝 0) := by
    refine (hclip.mono_left hU₀).congr fun n => integral_congr_ae ?_
    filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with ξ hξ
    change x (g ξ) = f (g ξ) at hξ
    exact congrArg (fun y => (P n (π n ξ) - y)^2) hξ.symm
  have hIn := (observation_support r hν hS ha hl hμ (j := id)
    (tendsto_id.mono_left hU₀) (hcV.isBounded.subset subset_closure) hPm
    (fun n σ => (abs_of_nonneg (clip_nonneg _)).le.trans (clip_le_one _)) hStrong).2 E hE hVE
  have hx : x ∈ lpMeas ℝ ℝ (J μ E) 2 μ.toMeasure :=
    inside_le r hν hS ha hl hμ E (subset_closure hIn)
  obtain ⟨w,hw,hxw⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  let B := w ⁻¹' Ioi (1/2 : ℝ)
  have hB : MeasurableSet[J μ E] B := hw.measurable measurableSet_Ioi
  have hAB : ∀ᵐ φ ∂μ.toMeasure, φ ∈ A ↔ φ ∈ B := by
    filter_upwards [hf.coeFn_toLp.symm.trans hxw] with φ hφ
    change f φ = w φ at hφ
    have he : φ ∈ B ↔ (1/2 : ℝ) < f φ := by
      change (1/2 : ℝ) < w φ ↔ (1/2 : ℝ) < f φ
      rw [hφ]
    rw [he]
    by_cases hφA : φ ∈ A <;> norm_num [f,hφA]
  have hAc : MeasurableSet[completed μ (J μ E)] A := ⟨⟨B,hB,hAB⟩,hAm⟩
  rwa [completed_J] at hAc

theorem footprint_le_join_of_cover {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure Config} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hi : Expands r)
    {D U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hcover : D ⊆ U ∪ V) :
    J μ D ≤ J μ U ⊔ J μ V := by
  by_cases hne : (U ∪ V).Nonempty
  · exact (footprint_le_rectangle_join μ hU hV hcover hne).trans
      (sup_le_sup (rectangleRecord_le_footprint r hν hS ha hl hμ hi Subset.rfl hU)
        (rectangleRecord_le_footprint r hν hS ha hl hμ hi Subset.rfl hV))
  · exact (Recovery.Plane.Footprint.J_mono (fun z hz => (hne ⟨z,hcover hz⟩).elim)).trans le_sup_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
