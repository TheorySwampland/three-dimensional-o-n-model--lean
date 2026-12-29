module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Weight
public import Mathlib.MeasureTheory.Function.L2Space

/-! The positive and negative parts of a signed square-integrable
representative define finite measures on the chosen observations. -/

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

theorem plus (U : Lp ℝ 2 ν) : Weight ν (fun x => max (U x) 0) :=
  ⟨(Lp.stronglyMeasurable U).measurable.max measurable_const,fun _ => le_max_right ..,
    (Lp.memLp U).pos_part.integrable (by norm_num)⟩

theorem minus (U : Lp ℝ 2 ν) : Weight ν (fun x => max (-U x) 0) :=
  ⟨(Lp.stronglyMeasurable U).measurable.neg.max measurable_const,fun _ => le_max_right ..,
    (Lp.memLp U).neg_part.integrable (by norm_num)⟩

omit [IsFiniteMeasure ν] in
theorem inner_value (U : Lp ℝ 2 ν) {f : Ω → ℝ} (hf : MemLp f 2 ν) :
    ⟪U,hf.toLp f⟫_ℝ = ∫ x, U x * f x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

theorem split_integral (U : Lp ℝ 2 ν) (hy : Measurable Y) (hg : Measurable g)
    (hh : MemLp (fun x => g (Y x)) 2 ν) :
    (∫ x, g x ∂((plus U).law Y).toMeasure) - (∫ x, g x ∂((minus U).law Y).toMeasure) =
      ∫ σ, U σ * g (Y σ) ∂ν := by
  have hp : MemLp (fun x => max (U x) 0) 2 ν := (Lp.memLp U).pos_part
  have hn : MemLp (fun x => max (-U x) 0) 2 ν := (Lp.memLp U).neg_part
  rw [(plus U).integral hy hg,(minus U).integral hy hg,
    ← integral_sub (show Integrable (fun x => max (U x) 0 * g (Y x)) ν from hp.integrable_mul hh)
      (show Integrable (fun x => max (-U x) 0 * g (Y x)) ν from hn.integrable_mul hh)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← sub_mul,max_zero_sub_max_neg_zero_eq_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
