module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Association.Planar
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
import ONModel3D.StatisticalMechanics.Prism.Volume

/-! Positive association for a free XY volume and its limit. The exterior
spin is constant, so extending the vector of squared coordinates preserves
its order. Only the first-coordinate monomial needs to lie in the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (internalBonds mem_internal)
open scoped InnerProductSpace Topology

variable {Λ : Finset Site} {β : ℝ} {n : ℕ} {B : (Site → ℝ) → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

def firstSquares (σ : SpinConfiguration 2) (x : Site) : ℝ := (σ x).val 0 ^ 2

theorem continuous_firstSquares : Continuous firstSquares :=
  continuous_pi fun x => ((EuclideanSpace.proj (0 : Fin (2 : ℕ+))).continuous.comp
    (continuous_spin 2 x)).pow 2

private def extendSquares (Λ : Finset Site) (u : ↥Λ → ℝ) (x : Site) : ℝ :=
  if h : x ∈ Λ then u ⟨x,h⟩ else firstSquares XY.aligned x

private theorem continuous_extendSquares (Λ : Finset Site) : Continuous (extendSquares Λ) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ Λ
  · simp only [extendSquares,dite_eq_left hx]
    exact continuous_apply _
  · simp only [extendSquares,dite_eq_right hx]
    exact continuous_const

private theorem monotone_extendSquares (Λ : Finset Site) : Monotone (extendSquares Λ) := by
  intro u v huv x
  by_cases hx : x ∈ Λ
  · simpa only [extendSquares,dite_eq_left hx] using huv ⟨x,hx⟩
  · simp only [extendSquares,dite_eq_right hx,le_refl]

private theorem firstSquares_fill (η : Pattern 2 Λ) :
    firstSquares (fillRegion Λ XY.aligned η) = extendSquares Λ (fun i => (η i).val 0 ^ 2) := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [firstSquares,fillRegion,extendSquares,hx]

private def sourceSite (e : ↥(internalBonds Λ)) : ↥Λ :=
  ⟨e.val.1,(mem_internal.mp e.property).1⟩

private def targetSite (e : ↥(internalBonds Λ)) : ↥Λ :=
  ⟨target e.val,(mem_internal.mp e.property).2⟩

private theorem internal_weight (β : ℝ) (η : Pattern 2 Λ) :
    weight β Λ 0 η =
      Real.exp (∑ e : ↥(internalBonds Λ), β * ⟪(η (sourceSite e)).val,(η (targetSite e)).val⟫_ℝ) := by
  rw [← Prism.freeWeight_fill β Λ XY.aligned,Prism.freeWeight_eq_sum,
    ← Finset.sum_coe_sort,Finset.mul_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  simp only [fillRegion,dite_eq_left hx,dite_eq_left hy,sourceSite,targetSite]

private theorem free_integral (β : ℝ) (Λ : Finset Site)
    {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(XY.freeLaw β Λ).toMeasure) =
      finiteExpectation β Λ 0 (fun η => F (fillRegion Λ XY.aligned η)) :=
  integral_volumeLaw β Λ 0 XY.aligned ⟨F,hF⟩

theorem freeLaw_amplitude_association (hβ : 0 ≤ β)
    (z : Fin n → Site) (hz : ∀ i, z i ∈ Λ) (hc : Continuous B) (hm : Monotone B) :
    (∫ σ, ∏ j, (σ (z j)).val 0 ∂(XY.freeLaw β Λ).toMeasure) *
      (∫ σ, B (firstSquares σ) ∂(XY.freeLaw β Λ).toMeasure) ≤
    ∫ σ, (∏ j, (σ (z j)).val 0) * B (firstSquares σ) ∂(XY.freeLaw β Λ).toMeasure := by
  let w (j) : ↥Λ := ⟨z j,hz j⟩
  have hw (η : Pattern 2 Λ) (j) : fillRegion Λ XY.aligned η (z j) = η (w j) :=
    dite_eq_left (hz j)
  have ha := continuous_spinProduct (N := 2) (fun _ => 0) z
  have hb : Continuous (fun σ => B (firstSquares σ)) := hc.comp continuous_firstSquares
  have hab : Continuous (fun σ => (∏ j, (σ (z j)).val 0) * B (firstSquares σ)) := ha.mul hb
  rw [free_integral β Λ ha,free_integral β Λ hb,free_integral β Λ hab]
  have hpos := partition_pos (N := 2) β Λ 0
  simp only [finiteExpectation,hw,firstSquares_fill]
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hpos hpos) hpos,← mul_assoc _ _ _]
  apply mul_le_mul_of_nonneg_right _ hpos.le
  rw [mul_comm _ (∫ η, weight β Λ 0 η ∂reference 2 Λ)]
  exact planar_amplitude_association sourceSite targetSite (J := fun _ => β)
    (fun _ => hβ) (weight β Λ 0) (internal_weight β) w (hc.comp (continuous_extendSquares Λ))
    (hm.comp (monotone_extendSquares Λ))

/-- The free limit preserves the correlation inequality at all nonnegative
inverse temperatures. Continuity is with respect to the product topology. -/
theorem free_amplitude_association (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (z : Fin n → Site) (hc : Continuous B) (hm : Monotone B) :
    (∫ σ, ∏ j, (σ (z j)).val 0 ∂ν.toMeasure) *
      (∫ σ, B (firstSquares σ) ∂ν.toMeasure) ≤
    ∫ σ, (∏ j, (σ (z j)).val 0) * B (firstSquares σ) ∂ν.toMeasure := by
  have ht : Tendsto (fun r => XY.freeLaw β (box r)) atTop (𝓝 ν) :=
    (isFreeBoundaryState_iff_tendsto β ν (fun _ => XY.aligned)).mp hν
  have hi {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
      Tendsto (fun r => ∫ σ, F σ ∂(XY.freeLaw β (box r)).toMeasure) atTop
        (𝓝 (∫ σ, F σ ∂ν.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F,hF⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht
  have ha := continuous_spinProduct (N := 2) (fun _ => 0) z
  have hb : Continuous (fun σ => B (firstSquares σ)) := hc.comp continuous_firstSquares
  refine le_of_tendsto_of_tendsto ((hi ha).mul (hi hb)) (hi (ha.mul hb)) ?_
  filter_upwards [eventually_subset_box (Finset.univ.image z)] with r hr
  exact freeLaw_amplitude_association hβ z
    (fun i => hr (Finset.mem_image_of_mem z (Finset.mem_univ i))) hc hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
