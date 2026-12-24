module

public import ONModel3D.StatisticalMechanics.ExternalField.Selected
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Law
public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Tail

/-! The exponential bound for the free component passes to the limit of
the free regions. Rotations about the field reach every transverse axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

open PhaseDiagram

variable {N : ℕ+} {β h : ℝ} {a e : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem admissible_axial (hae : a ≠ e) (h : ℝ) :
    Admissible a e h (axial e h) (0 : Profile N) where
  axis_field _ := ite_eq_right hae
  axis_pin _ := rfl
  pin_nonneg _ _ := le_rfl
  mass _ := by simp [axial]

theorem pair_decay (hβ : 0 ≤ β) (hh : 0 < h) (hae : a ≠ e)
    (hf : Tendsto (freeLaw β (unit e) h) atTop (𝓝 μ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Site,
      (∫ σ, (σ 0).val a * (σ x).val a ∂μ.toMeasure) ∈
        Set.Icc 0 (C * Real.exp (-(c * length x))) := by
  obtain ⟨c, C, hc, hC, hd⟩ := hasDecay (N := N) hβ h hh
  refine ⟨c, C, hc, hC, fun x => ?_⟩
  have hs (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val a :=
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  let F : C(SpinConfiguration N, ℝ) := ⟨fun σ => (σ 0).val a * (σ x).val a, (hs 0).mul (hs x)⟩
  have hl := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto μ).comp hf
  refine isClosed_Icc.mem_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop ({0, x} : Finset Site)] with Λ hΛ
  have h0 : (0 : Site) ∈ Λ := hΛ (Finset.mem_insert_self _ _)
  have hx : x ∈ Λ := hΛ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hr (y : Site) (hy : y ∈ Λ) (η : Pattern N Λ) :
      fillRegion Λ (fun _ => unit e) η y = η ⟨y, hy⟩ := dite_eq_left hy
  have he : (∫ σ, F σ ∂(freeLaw β (unit e) h Λ).toMeasure) =
      LeeYang.mean (action β Λ (axial e h) 0)
        (fun η => (η ⟨x, hx⟩).val a * (η ⟨0, h0⟩).val a) := by
    rw [integral_freeLaw, Upper.fieldExpectation_free]
    refine congrArg _ (funext fun η => ?_)
    change (fillRegion Λ (fun _ => unit e) η 0).val a *
      (fillRegion Λ (fun _ => unit e) η x).val a = _
    rw [hr 0 h0, hr x hx, mul_comm]
  have hb := hd a e hae Λ (axial e h) 0 (admissible_axial hae h) ⟨x, hx⟩ ⟨0, h0⟩
  have hz : length (x - 0) = length x := by rw [sub_zero]
  change (∫ σ, F σ ∂(freeLaw β (unit e) h Λ).toMeasure) ∈ _
  rw [he, ← hz]
  exact ⟨hb.1, hb.2.1⟩

/-- A state fixed by all rotations about the field decays along each transverse axis. -/
theorem transverse_of_free (hβ : 0 ≤ β) (hh : 0 < h) (hae : a ≠ e)
    (hf : Tendsto (freeLaw β (unit e) h) atTop (𝓝 μ))
    (hr : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotatePoint U (unit e) = unit e →
      rotateLaw U μ = μ) : HasTransverseDecay (unit e) μ := by
  obtain ⟨c, C, hc, _, hd⟩ := pair_decay hβ hh hae hf
  refine ⟨c/2, half_pos hc, fun y hy => ?_⟩
  let v := (unit a).val - y.val
  let U := (ℝ ∙ v)ᗮ.reflection
  have hea : ⟪(unit e).val, (unit a).val⟫_ℝ = 0 := by
    simp [unit, EuclideanSpace.inner_single_left, hae.symm]
  have hue : rotatePoint U (unit e) = unit e := by
    refine Subtype.ext (Submodule.reflection_mem_subspace_eq_self ?_)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hea, hy, sub_zero]
  have hua : rotatePoint U.symm y = unit a := by
    have h1 : U (unit a).val = y.val := Submodule.reflection_sub
      ((norm_eq_of_mem_sphere (unit a)).trans (norm_eq_of_mem_sphere y).symm)
    refine Subtype.ext ?_
    change U.symm y.val = _
    rw [← h1, U.symm_apply_apply]
  have hk (x : Site) : (∫ σ, ⟪y.val, (σ 0).val⟫_ℝ * ⟪y.val, (σ x).val⟫_ℝ ∂μ.toMeasure) =
      ∫ σ, (σ 0).val a * (σ x).val a ∂μ.toMeasure := by
    have hi := integral_pair_rotate U y x μ
    rw [hr U hue, hua] at hi
    rw [hi]
    simp [unit, EuclideanSpace.inner_single_left]
  dsimp only
  simp only [hk]
  refine ⟨fun x => (hd x).1, Summable.of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_pos _).le (hd x).1) (fun x => ?_)
    ((Mixed.summable_length (half_pos hc)).mul_left C)⟩
  refine (mul_le_mul_of_nonneg_left (hd x).2 (Real.exp_pos _).le).trans_eq ?_
  change Real.exp (c/2 * length x) * _ = _
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
