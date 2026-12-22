module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-! The two orthogonal coordinate products have nonpositive covariance for
the zero-field free XY law. The finite graph comparison is applied only
after all the specified sites are in the volume. Thus the choice of spin
used to fill its exterior never enters the limiting moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (internalBonds internal_subset mem_internal)
open scoped InnerProductSpace

variable {β : ℝ} {Λ : Finset Site} {n m : ℕ}

private def leftSite (e : ↥(internalBonds Λ)) : ↥Λ :=
  ⟨e.val.1,(mem_internal.mp e.property).1⟩

private def rightSite (e : ↥(internalBonds Λ)) : ↥Λ :=
  ⟨target e.val,(mem_internal.mp e.property).2⟩

private theorem internal_weight (β : ℝ) (η : Pattern 2 Λ) :
    weight β Λ 0 η =
      Real.exp (∑ e : ↥(internalBonds Λ), β * ⟪(η (leftSite e)).val,(η (rightSite e)).val⟫_ℝ) := by
  let f := field Λ 0 η
  have he : ∑ e ∈ internalBonds Λ, ⟪f e.1,f (target e)⟫_ℝ =
      ∑ e ∈ incidentBonds Λ, ⟪f e.1,f (target e)⟫_ℝ := by
    refine Finset.sum_subset internal_subset fun e _ h => ?_
    by_cases hx : e.1 ∈ Λ
    · have hy : target e ∉ Λ := fun hy => h (mem_internal.mpr ⟨hx,hy⟩)
      simp [f,field,hy]
    · simp [f,field,hx]
  change Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪f e.1,f (target e)⟫_ℝ) = _
  rw [← he,← Finset.sum_coe_sort,Finset.mul_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  simp only [f,field,dite_eq_left hx,dite_eq_left hy,leftSite,rightSite]

private theorem integral_freeLaw (β : ℝ) (Λ : Finset Site)
    {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(XY.freeLaw β Λ).toMeasure) =
      finiteExpectation β Λ 0 (fun η => F (fillRegion Λ XY.aligned η)) :=
  integral_volumeLaw β Λ 0 XY.aligned ⟨F,hF⟩

/-- The two tuples may overlap or have repetitions within either tuple. -/
theorem freeLaw_opposite (hβ : 0 ≤ β) (z : Fin n → Site) (w : Fin m → Site)
    (hz : ∀ i, z i ∈ Λ) (hw : ∀ i, w i ∈ Λ) :
    spinMoment (XY.freeLaw β Λ) (Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1))
      (Fin.append z w) ≤
    spinMoment (XY.freeLaw β Λ) (fun _ => 0) z * spinMoment (XY.freeLaw β Λ) (fun _ => 1) w := by
  let x (i) : ↥Λ := ⟨z i,hz i⟩
  let y (j) : ↥Λ := ⟨w j,hw j⟩
  have hc := continuous_spinProduct (N := 2) (fun _ => 0) z
  have hd := continuous_spinProduct (N := 2) (fun _ => 1) w
  have hx (η : Pattern 2 Λ) (i) : fillRegion Λ XY.aligned η (z i) = η (x i) := dite_eq_left (hz i)
  have hy (η : Pattern 2 Λ) (j) : fillRegion Λ XY.aligned η (w j) = η (y j) := dite_eq_left (hw j)
  have hm : Continuous fun σ : SpinConfiguration 2 =>
      (∏ i, (σ (z i)).val 0) * ∏ j, (σ (w j)).val 1 := hc.mul hd
  rw [spinMoment_append,spinMoment,spinMoment,integral_freeLaw β Λ hm,
    integral_freeLaw β Λ hc,integral_freeLaw β Λ hd]
  have hpos := partition_pos (N := 2) β Λ 0
  simp only [finiteExpectation,hx,hy]
  rw [div_mul_div_comm,div_le_div_iff₀ hpos (mul_pos hpos hpos),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hpos.le
  rw [mul_comm]
  exact AxialComparison.planar_integral_comparison leftSite rightSite
    (J := fun _ => β) (fun _ => hβ) (weight β Λ 0) (internal_weight β) x y

/-- No restriction on the coupling other than ferromagnetism is needed. -/
theorem freeState_opposite (hβ : 0 ≤ β) : OppositeAxes (XY.freeState β) 0 1 := by
  intro n m z w
  have ht := XY.tendsto_freeLaw hβ eventually_subset_box
  refine le_of_tendsto_of_tendsto (((continuous_spinMoment _ _).tendsto _).comp ht)
    ((((continuous_spinMoment _ _).tendsto _).comp ht).mul
      (((continuous_spinMoment _ _).tendsto _).comp ht)) ?_
  filter_upwards [eventually_subset_box (Finset.univ.image z),
    eventually_subset_box (Finset.univ.image w)] with r hz hw
  exact freeLaw_opposite hβ z w (fun i => hz (Finset.mem_image_of_mem z (Finset.mem_univ i)))
    (fun j => hw (Finset.mem_image_of_mem w (Finset.mem_univ j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
