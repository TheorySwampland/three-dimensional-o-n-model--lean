module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Fixed.Value
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Eventual agreement of the finite records implies convergence of
the fiber masses and of bounded observables integrated on each fiber. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed

open MeasureTheory Filter
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {u : Ξ → I} {Y : Ξ → ℝ}
    {r : ℕ → Ξ → I} {V : ℕ → Ξ → ℝ}

omit [Fintype I] in
theorem fiber (hr : ∀ n, Measurable (r n)) (hu : Measurable u)
    (he : ∀ᵐ x ∂ρ, ∀ᶠ n in atTop, r n x = u x)
    (hv : ∀ n, Measurable (V n)) (hV : ∀ n x, V n x ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ᵐ x ∂ρ, Tendsto (fun n => V n x) atTop (𝓝 (Y x))) (i : I) :
    Tendsto (fun n => ∫ x in {x | r n x = i}, V n x ∂ρ)
      atTop (𝓝 (∫ x in {x | u x = i}, Y x ∂ρ)) := by
  let H n := {x | r n x = i}.indicator (V n)
  have hm (n) : Measurable (H n) := (hv n).indicator (hr n (measurableSet_singleton i))
  have hb (n x) : ‖H n x‖ ≤ 1 := by
    by_cases hx : r n x = i
    · rw [show H n x = V n x from Set.indicator_of_mem hx _,Real.norm_of_nonneg (hV n x).1]
      exact (hV n x).2
    rw [show H n x = 0 from Set.indicator_of_notMem hx _,norm_zero]
    exact zero_le_one
  have hc : ∀ᵐ x ∂ρ, Tendsto (fun n => H n x) atTop (𝓝 ({x | u x = i}.indicator Y x)) := by
    filter_upwards [he,ht] with x hx hx'
    by_cases hi : u x = i
    · rw [Set.indicator_of_mem (show x ∈ {x | u x = i} from hi)]
      exact hx'.congr' (hx.mono fun n hn =>
        (Set.indicator_of_mem (show x ∈ {x | r n x = i} from hn.trans hi) _).symm)
    rw [Set.indicator_of_notMem (show x ∉ {x | u x = i} from hi)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    exact (Set.indicator_of_notMem (show x ∉ {x | r n x = i} from fun h => hi (hn.symm.trans h)) _).symm
  have h := tendsto_integral_of_dominated_convergence (F := H)
    (fun _ => 1) (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hb n)) hc
  have hf (n) : MeasurableSet {x | r n x = i} := hr n (measurableSet_singleton i)
  have hg : MeasurableSet {x | u x = i} := hu (measurableSet_singleton i)
  simpa only [H,integral_indicator (hf _),integral_indicator hg] using h

omit [Fintype I] in
theorem mass (hr : ∀ n, Measurable (r n)) (hu : Measurable u)
    (he : ∀ᵐ x ∂ρ, ∀ᶠ n in atTop, r n x = u x) (i : I) :
    Tendsto (fun n => ρ.real {x | r n x = i}) atTop (𝓝 (ρ.real {x | u x = i})) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    (fiber hr hu he (V := fun _ _ => 1) (Y := fun _ => 1)
      (fun _ => measurable_const) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
      (.of_forall fun _ => tendsto_const_nhds) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed
