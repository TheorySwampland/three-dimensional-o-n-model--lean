module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Free
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Two

/-! Window factors have the same mean in every stationary field state and
in every local limit of free regions. The components orthogonal to a
transverse axis therefore have a common law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram

variable {N : ℕ+} {β h : ℝ} {a e : Fin N} {S : Finset Site} {z l : Profile N}
  {μ ν η : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_upper (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e) (hw : IsWindow a (h/16) S z l) :
    ∃ p : ℝ, IsLimitGain β e h z l p ∧
      IsUpper β (unit e) h (windowTest S z l) (Real.exp p) := by
  have hm := Mixed.hasMixedDecay (N := N) (hasDecay hβ.le)
  have hr : 0 ≤ h/16 := by positivity
  have hs : 16 * (h/16) ≤ h := by linarith
  obtain ⟨p, hp⟩ := hasLimitGain hβ hm hh a e hae (h/16) hr hs S z l hw
  exact ⟨p, hp, isUpper (Mixed.hasDecoupling hm hh) hae hr hs hw hp⟩

theorem tendsto_gain {p : ℝ} (hp : IsLimitGain β e h z l p) :
    Tendsto (fun Λ => gain β e h Λ z l) atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := hp (ε/2) (half_pos hε)
  refine ⟨box R, fun Λ hΛ => ?_⟩
  have hm : move 0 (box R) ⊆ Λ := by
    intro x hx
    apply hΛ
    rw [← zero_add x] at hx
    exact (mem_move 0 x).mp hx
  have h0 (y : Profile N) : moved 0 y = y := funext fun x => congrArg y (sub_zero x)
  have := hR Λ 0 hm
  rw [h0, h0] at this
  exact this.trans_lt (half_lt_self hε)

/-- Every local limit of the free regions reads the limiting gain. -/
theorem free_window (hw : IsWindow a (h/16) S z l) {p : ℝ} (hp : IsLimitGain β e h z l p)
    (hη : MapClusterPt η atTop (freeLaw β (unit e) h)) :
    (∫ σ, windowTest S z l σ ∂η.toMeasure) = Real.exp p := by
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hη
  have hl := ((ProbabilityMeasure.continuous_integral_continuousMap
    (windowTest S z l)).tendsto η).comp hu
  refine tendsto_nhds_unique hl ((((tendsto_gain hp).mono_left hU).rexp).congr' ?_)
  filter_upwards [hU (eventually_ge_atTop S)] with Λ hΛ
  have h0 (y : Profile N) : moved 0 y = y := funext fun x => congrArg y (sub_zero x)
  have hm : move 0 S ⊆ Λ := by
    intro x hx
    apply hΛ
    rw [← zero_add x] at hx
    exact (mem_move 0 x).mp hx
  have he := Upper.expectation_window β e h hw.field_support hw.pin_support hm
    (fun _ => unit e)
  have hs (σ : SpinConfiguration N) : shift 0 σ = σ := funext fun x => congrArg σ (zero_add x)
  simp only [h0, hs] at he
  exact he.symm.trans (integral_freeLaw β (unit e) h Λ (windowTest S z l)).symm

theorem positive_of_stationary (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ)
    (hη : MapClusterPt η atTop (freeLaw β (unit e) h)) :
    μ.map (Replacement.positive (unit a)) = η.map (Replacement.positive (unit a)) := by
  refine positive_law_eq (r := h/16) (by positivity) fun S z l hw => ?_
  obtain ⟨p, hp, hu⟩ := exists_upper hβ hh hae hw
  exact (hu.integral_le ht hμ).trans_eq (free_window hw hp hη).symm

/-- Window means are determined by the law of the other components. -/
theorem window_eq (hw : IsWindow a (h/16) S z l)
    (hp : μ.map (Replacement.positive (unit a)) = ν.map (Replacement.positive (unit a))) :
    (∫ σ, windowTest S z l σ ∂μ.toMeasure) = ∫ σ, windowTest S z l σ ∂ν.toMeasure := by
  have hs (s : Spin N) (j : Fin N) (hj : j ≠ a) : (Sign.upper (unit a) s).val j = s.val j := by
    have ho : ⟪(unit j).val, (unit a).val⟫_ℝ = 0 := by
      simp [unit, EuclideanSpace.inner_single_left, hj]
    have hu := Replacement.height_other_upper ho s
    simpa [Sign.height, unit, EuclideanSpace.inner_single_left] using hu
  have he (σ : SpinConfiguration N) :
      windowTest S z l (Replacement.positive (unit a) σ) = windowTest S z l σ := by
    refine congrArg Real.exp (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : j = a
    · subst hj
      rw [hw.axis_field, hw.axis_pin]
      simp
    · rw [show (Replacement.positive (unit a) σ x).val j = (σ x).val j from hs (σ x) j hj]
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, windowTest S z l σ ∂(ρ.map (Replacement.positive (unit a))).toMeasure) =
        ∫ σ, windowTest S z l σ ∂ρ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (Replacement.continuous_positive (unit a)).measurable.aemeasurable
        (windowTest S z l).continuous.aestronglyMeasurable]
    simp only [he]
  rw [← hi μ, hp, hi ν]

theorem positive_of_le (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ)
    (hν : IsFieldGibbs β (unit e) h ν) {C : ℝ≥0} (hc : ν.toMeasure ≤ C • μ.toMeasure) :
    ν.map (Replacement.positive (unit a)) = μ.map (Replacement.positive (unit a)) := by
  obtain ⟨η, hη⟩ := exists_clusterPt_of_compactSpace (map (freeLaw β (unit e) h) atTop)
  refine positive_law_eq (r := h/16) (by positivity) fun S z l hw => ?_
  obtain ⟨p, hp, hu⟩ := exists_upper hβ hh hae hw
  have hm := (window_eq hw (positive_of_stationary hβ hh hae ht hμ hη)).trans
    (free_window hw hp hη)
  exact ((hu.integral_eq ht hμ hm hν hc).trans hm.symm).le

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
