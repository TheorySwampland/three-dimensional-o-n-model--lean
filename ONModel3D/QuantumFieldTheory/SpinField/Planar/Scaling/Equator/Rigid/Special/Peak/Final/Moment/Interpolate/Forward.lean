module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Interpolate.Step
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! Pass to a derivative estimate without assuming analytic dependence at the limiting scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open Source.Expansion (Series)
open scoped Topology

namespace Interpolate

variable {C D K p q h t ε : ℝ} {f u : ℝ → ℝ}


theorem Increment.derivative (h : Increment C f) (hf : HasDerivAt f D 0) : |D| ≤ C := by
  refine le_of_tendsto hf.tendsto_slope_zero_right.abs ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with t ht
  have hp := ht.1
  simp only [zero_add,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
  exact (inv_mul_le_iff₀ hp).mpr ((h _ ⟨hp.le,ht.2⟩).trans_eq (mul_comm ..))

theorem forward (hp : 0 < p) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ A ≥ (1:ℝ), ∀ {D C : ℝ} {f : ℝ → ℝ}, 0 ≤ C → D ∈ Ioc (0:ℝ) 1 →
      Controlled C p f → (∀ t ∈ Icc (0:ℝ) (1/2), |f t| ≤ C*D) →
      Increment (A*C*D^(1-ε)) f := by
  obtain ⟨A,hA,ha⟩ := partial_bound hp he
  refine ⟨A,hA,?_⟩
  intro D C f hC hD hc hs t ht
  have hi : Tendsto (fun r : ℝ => A*C*D^(1-ε)*t + 2*C*r) (𝓝[>] 0)
      (𝓝 (A*C*D^(1-ε)*t)) := by
    have hj : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using
      ((hj.const_mul (2*C)).const_add (A*C*D^(1-ε)*t))
  refine ge_of_tendsto hi ?_
  filter_upwards [Ioc_mem_nhdsGT hD.1] with r hr
  obtain ⟨g,hg⟩ := hc r ⟨hr.1,hr.2.trans hD.2⟩
  have hm := ha hC hD hc hs r hr g hg t ht
  have h₁ := hg.2 t ⟨ht.1,ht.2.trans (by norm_num)⟩
  have h₂ := hg.2 0 ⟨le_rfl,by norm_num⟩
  have hh := abs_sub_le (f t) (g t) (f 0)
  rw [abs_sub_comm (f t) (g t)] at hh
  linarith only [hh,abs_sub_le (g t) (g 0) (f 0),h₁,h₂,hm]

end Interpolate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
