module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport

/-! For two transported records, the difference of their actual
conditional forecasts has a limiting squared norm on the field law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Transport (record embed project_field)
open Recovery.Separation.Transfer (Square)
open scoped Topology RealInnerProductSpace

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] {ρ : Measure Ξ}
    {ν : Measure Ω} {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : ℕ → Ω → Field 2}

/-- Compare the two projected limits through the common coupling and
return the squared error to the original spin law. -/
theorem forecast_limit (r : Realization ρ ν μ π G F)
    {D₁ D₀ : ℕ → MeasurableSpace Ω} {J₁ J₀ : Set.Iic (instMeasurableSpaceField 2)}
    (h₁ : Transports ρ ν μ π G D₁ J₁.val) (h₀ : Transports ρ ν μ π G D₀ J₀.val)
    {b : ℕ → Ω → ℝ} {X : Field 2 → ℝ}
    (hb : ∀ n, MemLp (b n) 2 ν) (hX : MemLp X 2 μ.toMeasure)
    (hs : Square ρ (fun n => b n ∘ π n) (X ∘ G)) :
    Tendsto (fun n => ∫ σ, (ν[b n | D₁ n] σ - ν[b n | D₀ n] σ)^2 ∂ν)
      atTop (𝓝 (‖(record μ.toMeasure h₁.limit).starProjection (hX.toLp X) -
        (record μ.toMeasure h₀.limit).starProjection (hX.toLp X)‖^2)) := by
  let P (D : ℕ → MeasurableSpace Ω) (n : ℕ) := ν[b n | D n] ∘ π n
  have hS₁ := h₁.project hX hb hs
  have hS₀ := h₀.project hX hb hs
  let f₁ (n : ℕ) := (hS₁.varying n).toLp (P D₁ n)
  let f₀ (n : ℕ) := (hS₀.varying n).toLp (P D₀ n)
  let x₁ := (record μ.toMeasure h₁.limit).starProjection (hX.toLp X)
  let x₀ := (record μ.toMeasure h₀.limit).starProjection (hX.toLp X)
  have ht₁ : Tendsto f₁ atTop (𝓝 (embed r.field x₁)) :=
    (Recovery.Plane.Transport.tendsto_iff (fun n => (hS₁.varying n).coeFn_toLp)
      (project_field r.field h₁.limit hX.coeFn_toLp)).mpr hS₁
  have ht₀ : Tendsto f₀ atTop (𝓝 (embed r.field x₀)) :=
    (Recovery.Plane.Transport.tendsto_iff (fun n => (hS₀.varying n).coeFn_toLp)
      (project_field r.field h₀.limit hX.coeFn_toLp)).mpr hS₀
  have ht := (ht₁.sub ht₀).norm.pow 2
  rw [← map_sub,(embed r.field).norm_map] at ht
  refine ht.congr fun n => ?_
  have hs₁ : ⇑(f₁ n) =ᵐ[ρ] P D₁ n := (hS₁.varying n).coeFn_toLp
  have hs₀ : ⇑(f₀ n) =ᵐ[ρ] P D₀ n := (hS₀.varying n).coeFn_toLp
  change ‖f₁ n-f₀ n‖^2 = (∫ σ, _ ∂ν)
  calc
    _ = ∫ ξ, (P D₁ n ξ - P D₀ n ξ)^2 ∂ρ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (f₁ n) (f₀ n),hs₁,hs₀] with ξ hsub hq₁ hq₀
      simp only [hsub,Pi.sub_apply,hq₁,hq₀,Real.inner_apply,sq]
    _ = _ := by
      let H (σ : Ω) := (ν[b n | D₁ n] σ - ν[b n | D₀ n] σ)^2
      have hr₁ : Measurable (ν[b n | D₁ n]) :=
        stronglyMeasurable_condExp.measurable.mono (h₁.le n) le_rfl
      have hr₀ : Measurable (ν[b n | D₀ n]) :=
        stronglyMeasurable_condExp.measurable.mono (h₀.le n) le_rfl
      have hm : Measurable H := (hr₁.sub hr₀).pow_const _
      have he := integral_map (r.mesh n).aemeasurable (f := H) hm.aestronglyMeasurable
      rw [(r.mesh n).map_eq] at he
      exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
