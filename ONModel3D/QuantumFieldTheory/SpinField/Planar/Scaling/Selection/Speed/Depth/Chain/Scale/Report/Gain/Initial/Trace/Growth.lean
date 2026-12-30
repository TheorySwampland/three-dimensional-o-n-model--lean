module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomials in the logarithm of the inverse scale. A single bound may include all counting and radius factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Filter Real
open scoped Topology

def Poly (f : ℝ → ℝ) : Prop :=
  ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ), 0 ≤ f d ∧ f d ≤ C*(1-log d)^J

theorem close_to_zero {e : ℝ} (he : 0 < e) : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < e :=
  Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds he))

theorem log_large {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) : 1 ≤ 1-log d :=
  by linarith only [log_nonpos hd.le hd']

namespace Poly

variable {f g : ℝ → ℝ}

theorem const {x : ℝ} (hx : 0 ≤ x) : Poly (fun _ => x) := by
  refine ⟨1+x,le_add_of_nonneg_right hx,0,Eventually.of_forall fun _ => ⟨hx,?_⟩⟩
  rw [pow_zero,mul_one]
  exact le_add_of_nonneg_left zero_le_one

theorem add (h : Poly f) (h' : Poly g) : Poly (fun d => f d + g d) := by
  obtain ⟨C,hC,j,hj⟩ := h
  obtain ⟨D,hD,k,hk⟩ := h'
  refine ⟨C+D,hC.trans (le_add_of_nonneg_right (zero_le_one.trans hD)),j+k,?_⟩
  filter_upwards [close_to_zero one_pos,hj,hk] with d hd hf hg
  have hl := log_large hd.1 hd.2.le
  rw [add_mul]
  refine ⟨add_nonneg hf.1 hg.1,add_le_add (hf.2.trans ?_) (hg.2.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.le_add_right j k))
      (zero_le_one.trans hC)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.le_add_left k j))
    (zero_le_one.trans hD)

theorem mul (h : Poly f) (h' : Poly g) : Poly (fun d => f d * g d) := by
  obtain ⟨C,hC,j,hj⟩ := h
  obtain ⟨D,hD,k,hk⟩ := h'
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,j+k,?_⟩
  filter_upwards [hj,hk] with d hf hg
  refine ⟨mul_nonneg hf.1 hg.1,(mul_le_mul hf.2 hg.2 hg.1 (hf.1.trans hf.2)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem pow (h : Poly f) (n : ℕ) : Poly (fun d => f d ^ n) := by
  obtain ⟨C,hC,j,hj⟩ := h
  refine ⟨C^n,one_le_pow₀ hC,j*n,?_⟩
  filter_upwards [hj] with d hf
  rw [pow_mul,← mul_pow]
  exact ⟨pow_nonneg hf.1 _,pow_le_pow_left₀ hf.1 hf.2 _⟩

theorem absorb (h : Poly f) {e : ℝ} (he : 0 < e) : ∀ᶠ d in 𝓝[>] (0:ℝ), f d*d^e ≤ 1 := by
  obtain ⟨C,_,j,hj⟩ := h
  obtain ⟨δ,hδ,_,h⟩ := absorb_log C j he
  filter_upwards [close_to_zero hδ,hj] with d hd hf
  exact (mul_le_mul_of_nonneg_right hf.2 (rpow_nonneg hd.1.le _)).trans (h d hd.1 hd.2.le)

end Poly

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
