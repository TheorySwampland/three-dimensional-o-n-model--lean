module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Remove the compact interior restrictions by domination, first for
the square cost of the weights and then for the limiting pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology
namespace Response

variable {X : Type} [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : Measure X} {F : ι → X → ℝ} {f w : X → ℝ}

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]

theorem weak {U : Set X} (hU : IsOpen U) {M : ℝ}
    (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    (ht : ∀ v : X → ℝ, Continuous v → HasCompactSupport v → tsupport v ⊆ U →
      Tested l μ F f v)
    (hw : MemLp w 2 μ) (hc : ContinuousOn w U)
    (hs : ∀ᵐ x ∂μ, x ∈ U ∨ w x = 0)
    (hi : Integrable (fun x => f x*w x) μ) : Tested l μ F f w := by
  obtain ⟨v,hv,hb,ht'⟩ := cutoff_weight hU hc
  have hm (n) := ht (v n) (hv n).1 (hv n).2.1 (hv n).2.2
  have hl (n) : MemLp (v n) 2 μ := local_square (hv n).2.1 (hv n).1 Set.Subset.rfl
  refine approximation hF hw hi v hl hm ?_ ?_
  · have hd (n : ℕ) : Integrable (fun x => (w x - v n x)^2) μ :=
      (hw.sub (hl n)).integrable_sq
    have hb' (n) : ∀ᵐ x ∂μ, ‖(w x - v n x)^2‖ ≤ (w x)^2 := by
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb n x).2 2

    have hc' : ∀ᵐ x ∂μ, Tendsto (fun n => (w x - v n x)^2) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [hs] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht' x hx] with n hn
      simp [hn]
    have ht'' := tendsto_integral_of_dominated_convergence
      (fun x => (w x)^2) (fun n => (hd n).aestronglyMeasurable) hw.integrable_sq hb' hc'
    simpa only [cost,integral_zero] using ht''
  refine tendsto_integral_of_dominated_convergence (fun x => |f x*w x|)
    (fun n => (hm n).integrable.aestronglyMeasurable) hi.abs ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n x).1 (abs_nonneg _)
  filter_upwards [hs] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht' x hx] with n hn
  exact congrArg (f x * ·) hn.symm

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
