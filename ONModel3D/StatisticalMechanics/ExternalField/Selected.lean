module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Free
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orbit

/-! All conclusions about one inverse temperature and one positive field.
They are transported between directions by a rotation of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

open PhaseDiagram

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The single stationary state of a positive field, with its extremality
in terms of Gibbs laws of bounded density. -/
structure IsSelected (β : ℝ) (e : Spin N) (h : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  stationary : IsTranslationInvariant μ
  gibbs : IsFieldGibbs β e h μ
  unique : ∀ ν, IsTranslationInvariant ν → IsFieldGibbs β e h ν → ν = μ
  dominated : ∀ ν, IsFieldGibbs β e h ν → ∀ C : ℝ≥0, ν.toMeasure ≤ C • μ.toMeasure → ν = μ
  free : Tendsto (freeLaw β e h) atTop (𝓝 μ)
  transverse : HasTransverseDecay e μ

theorem freeLaw_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (β : ℝ) (e : Spin N) (h : ℝ)
    (Λ : Finset Site) : freeLaw β (rotatePoint U e) h Λ = rotateLaw U (freeLaw β e h Λ) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro G
  have hG := (G.continuous.comp (rotateConfig U).continuous)
  rw [rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable G.continuous.aestronglyMeasurable]
  have h₁ := integral_freeLaw β (rotatePoint U e) h Λ G.toContinuousMap
  have h₂ := integral_freeLaw β e h Λ ⟨_, hG⟩
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have hz : U ∘ (0 : Site → SpinSpace N) = 0 := funext fun _ => U.map_zero
  have hq (F : Pattern N Λ → ℝ) : finiteExpectation β Λ 0 F =
      finiteExpectation β Λ 0 fun η => F (rotatePattern U Λ η) := by
    have hr := rotate_expectation U β Λ 0 F
    rwa [hz] at hr
  have ht (η : Pattern N Λ) : Real.exp (h * ∑ i, ⟪(rotatePoint U e).val,
      (rotatePattern U Λ η i).val⟫_ℝ) = Real.exp (h * ∑ i, ⟪e.val, (η i).val⟫_ℝ) := by
    refine congrArg (fun t : ℝ => Real.exp (h * t)) (Finset.sum_congr rfl fun i _ => ?_)
    exact U.inner_map_map _ _
  have hf (η : Pattern N Λ) : fillRegion Λ (fun _ => rotatePoint U e) (rotatePattern U Λ η) =
      rotateConfig U (fillRegion Λ (fun _ => e) η) := rotate_fill U Λ (fun _ => e) η
  refine congrArg₂ (· / ·) ((hq _).trans ?_) ((hq _).trans ?_)
  · exact congrArg _ (funext fun η => congrArg₂ (fun s t => G s * t) (hf η) (ht η))
  · exact congrArg _ (funext ht)

theorem IsSelected.eq (hμ : IsSelected β e h μ) :
    IsTranslationInvariant ν ∧ IsFieldGibbs β e h ν ↔ ν = μ :=
  ⟨fun hν => hμ.unique ν hν.1 hν.2, by rintro rfl; exact ⟨hμ.stationary, hμ.gibbs⟩⟩

theorem rotatePoint_symm (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (e : Spin N) :
    rotatePoint U.symm (rotatePoint U e) = e :=
  Subtype.ext (U.symm_apply_apply e.val)

theorem integral_pair_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (y : Spin N) (x : Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    (∫ σ, ⟪y.val, (σ 0).val⟫_ℝ * ⟪y.val, (σ x).val⟫_ℝ ∂(rotateLaw U μ).toMeasure) =
      ∫ σ, ⟪(rotatePoint U.symm y).val, (σ 0).val⟫_ℝ *
        ⟪(rotatePoint U.symm y).val, (σ x).val⟫_ℝ ∂μ.toMeasure := by
  have hs (x : Site) : Continuous fun σ : SpinConfiguration N => ⟪y.val, (σ x).val⟫_ℝ :=
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply x))
  have hc : Continuous fun σ : SpinConfiguration N =>
      ⟪y.val, (σ 0).val⟫_ℝ * ⟪y.val, (σ x).val⟫_ℝ := (hs 0).mul (hs x)
  rw [rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hc.aestronglyMeasurable]
  have hi (s : Spin N) : ⟪y.val, U s.val⟫_ℝ = ⟪U.symm y.val, s.val⟫_ℝ := by
    rw [← U.inner_map_map (U.symm y.val), U.apply_symm_apply]
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    congrArg₂ (· * ·) (hi (σ 0)) (hi (σ x)))

theorem IsSelected.rotate (hμ : IsSelected β e h μ) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    IsSelected β (rotatePoint U e) h (rotateLaw U μ) := by
  have hb {ν : ProbabilityMeasure (SpinConfiguration N)}
      (hν : IsFieldGibbs β (rotatePoint U e) h ν) : IsFieldGibbs β e h (rotateLaw U.symm ν) := by
    have := hν.rotate U.symm
    rwa [rotatePoint_symm] at this
  have hc {ν : ProbabilityMeasure (SpinConfiguration N)} (he : rotateLaw U.symm ν = μ) :
      ν = rotateLaw U μ := by
    rw [← he]
    exact (rotateLaw_symm U.symm ν).symm
  refine ⟨stationary_rotate U hμ.stationary, hμ.gibbs.rotate U, ?_, ?_, ?_, ?_⟩
  · exact fun ν ht hν => hc (hμ.unique _ (stationary_rotate U.symm ht) (hb hν))
  · intro ν hν C hd
    refine hc (hμ.dominated _ (hb hν) C ?_)
    have hm := Measure.map_mono hd (rotateConfig U.symm).measurable
    rw [Measure.map_smul C (rotateConfig U.symm).measurable.aemeasurable] at hm
    have he : μ.toMeasure = (rotateLaw U μ).toMeasure.map (rotateConfig U.symm) :=
      congrArg ProbabilityMeasure.toMeasure (rotateLaw_symm U μ).symm
    rwa [← he] at hm
  · have he : freeLaw β (rotatePoint U e) h = fun Λ => rotateLaw U (freeLaw β e h Λ) :=
      funext (freeLaw_rotate U β e h)
    rw [he]
    exact ((continuous_rotateLaw U).tendsto μ).comp hμ.free
  · obtain ⟨c, hc', hd⟩ := hμ.transverse
    refine ⟨c, hc', fun y hy => ?_⟩
    have hu : ⟪e.val, (rotatePoint U.symm y).val⟫_ℝ = 0 := by
      rw [← hy]
      change ⟪e.val, U.symm y.val⟫_ℝ = ⟪U e.val, y.val⟫_ℝ
      rw [← U.inner_map_map, U.apply_symm_apply]
    simpa only [integral_pair_rotate] using hd _ hu

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
