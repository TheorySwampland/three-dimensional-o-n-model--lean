module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Signed

/-! The square bound for the mass of an event uses the norm of the
representative alone. The event can be discontinuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} {Y : Ω → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}

open scoped InnerProductSpace

variable [IsFiniteMeasure ν]

theorem inner_indicator (U : Lp ℝ 2 ν) {D : Set Ω} (hd : MeasurableSet D) :
    (∫ x, U x * D.indicator (fun _ => (1:ℝ)) x ∂ν)^2 ≤ ‖U‖^2 * ν.real D := by
  let f := D.indicator (fun _ => (1:ℝ))
  have hf : MemLp f 2 ν := (memLp_const 1).indicator hd.nullMeasurableSet
  let V := hf.toLp f
  have hv : ‖V‖^2 = ν.real D := by
    rw [← real_inner_self_eq_norm_sq,← integral_indicator_one hd,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    change V x = f x at hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    by_cases h : x ∈ D <;> simp [f,h]
  rw [← inner_value U hf,← hv,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm U V) _

theorem split_bound (U : Lp ℝ 2 ν) (hy : Measurable Y) (he : MeasurableSet E) :
    (((plus U).law Y).toMeasure.real E - ((minus U).law Y).toMeasure.real E)^2 ≤
      ‖U‖^2 * ν.real {σ | Y σ ∈ E} := by
  let g := E.indicator (fun _ => (1:ℝ))
  have h : (fun σ => g (Y σ)) = (Y ⁻¹' E).indicator (fun _ => (1:ℝ)) := by
    funext σ
    by_cases hm : Y σ ∈ E <;> simp [g,hm]
  have hh : MemLp (fun σ => g (Y σ)) 2 ν := by
    rw [h]
    exact (memLp_const 1).indicator (hy he).nullMeasurableSet
  rw [← integral_indicator_one he,← integral_indicator_one he]
  have hg : Measurable g := measurable_const.indicator he
  change ((∫ x, g x ∂((plus U).law Y).toMeasure) - (∫ x, g x ∂((minus U).law Y).toMeasure))^2 ≤ _
  rw [split_integral U hy hg hh]
  refine (congrArg (· ^ 2) (integral_congr_ae (.of_forall fun σ =>
    congrArg (U σ * ·) (congrFun h σ)))).trans_le ?_
  exact inner_indicator U (hy he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
