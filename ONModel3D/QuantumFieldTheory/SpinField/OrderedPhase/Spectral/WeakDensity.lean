module

public import Mathlib.MeasureTheory.Function.L2Space
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakBall

/-! Weak limits of uniformly bounded densities on a finite measure space.
The limit is represented by one real function for all square-integrable
tests, with no need to choose simultaneous pointwise representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {v : ℕ → X → ℝ}

theorem tendsto_integral_mul_of_inner (hv : ∀ n, MemLp (v n) 2 μ) {u : Lp ℝ 2 μ}
    (h : ∀ z : Lp ℝ 2 μ, Tendsto (fun n => ⟪z,(hv n).toLp (v n)⟫_ℝ) atTop (𝓝 ⟪z,u⟫_ℝ))
    (f : X → ℝ) (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ x, v n x * f x ∂μ) atTop (𝓝 (∫ x, u x * f x ∂μ)) := by
  have he (g : X → ℝ) (hg : MemLp g 2 μ) :
      ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x, g x * f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  rw [← he u (Lp.memLp u),Lp.toLp_coeFn]
  exact (h (hf.toLp f)).congr fun n => he (v n) (hv n)

theorem exists_bound_toLp [IsFiniteMeasure μ] (hv : ∀ n, MemLp (v n) 2 μ)
    (C : ℝ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ C) :
    ∃ B : ℝ, ∀ n, ‖(hv n).toLp (v n)‖ ≤ B := by
  have hc : MemLp (fun _ : X => C) 2 μ := memLp_const C
  refine ⟨‖hc.toLp _‖,fun n => Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [(hv n).coeFn_toLp,hc.coeFn_toLp,hb n] with x hx hy hz
  rw [hx,hy]
  exact hz.trans (Real.le_norm_self C)

theorem exists_weak_density [IsFiniteMeasure μ] (C : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (v n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (u : X → ℝ), StrictMono k ∧ MemLp u 2 μ ∧
      ∀ f : X → ℝ, MemLp f 2 μ →
        Tendsto (fun n => ∫ x, v (k n) x * f x ∂μ) atTop (𝓝 (∫ x, u x * f x ∂μ)) := by
  have hv (n) : MemLp (v n) 2 μ := MemLp.of_bound (hm n) C (hb n)
  obtain ⟨B,hB⟩ := exists_bound_toLp hv C hb
  obtain ⟨k,u,hk,hu⟩ := exists_subseq_inner_tendsto (fun n => (hv n).toLp (v n)) B hB
  exact ⟨k,u,hk,Lp.memLp u,tendsto_integral_mul_of_inner (v := v ∘ k) (fun n => hv (k n)) hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
