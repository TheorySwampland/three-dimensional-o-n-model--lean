module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Vanishing
import Mathlib.Tactic.Positivity

/-! Compare finite-volume readings through a prescribed order on the punctured real axis. The constants here may depend on the volume, since the conclusion is an exact identity of complex Taylor coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Approximation

open Finset Filter
open scoped Classical Topology

variable {k l n : ℕ} {f g h : ℝ → ℝ} {C : ℝ}

def Agrees (k : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖f t - g t‖ ≤ C * ‖t‖^(k+1)

theorem Agrees.eventually (he : f =ᶠ[𝓝[≠] (0:ℝ)] g) : Agrees k f g := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [he] with t ht
  rw [ht,sub_self,norm_zero,zero_mul]

theorem Agrees.symm (h₀ : Agrees k f g) : Agrees k g f := by
  obtain ⟨C,hC,hf⟩ := h₀
  refine ⟨C,hC,hf.mono fun _ ht => ?_⟩
  rw [norm_sub_rev]
  exact ht

theorem Agrees.trans (h₀ : Agrees k f g) (h₁ : Agrees k g h) : Agrees k f h := by
  obtain ⟨C,hC,hf⟩ := h₀
  obtain ⟨B,hB,hg⟩ := h₁
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [hf,hg] with t ht ht'
  have he := dist_triangle (f t) (g t) (h t)
  simp only [dist_eq_norm] at he
  rw [add_mul]
  exact he.trans (add_le_add ht ht')

theorem Agrees.sum {I : Type} (s : Finset I) {f g : I → ℝ → ℝ}
    (he : ∀ i ∈ s, Agrees k (f i) (g i)) :
    Agrees k (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) := by
  choose! B hB hb using he
  refine ⟨∑ i ∈ s, B i,sum_nonneg hB,?_⟩
  filter_upwards [(eventually_all_finset s).mpr hb] with t ht
  rw [← sum_sub_distrib,sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum ht)

theorem Agrees.mul (h₀ : Agrees k f g) (b : ℝ → ℝ) (hC : 0 ≤ C)
    (hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖b t‖ ≤ C) :
    Agrees k (fun t => b t * f t) (fun t => b t * g t) := by
  obtain ⟨B,hB,hf⟩ := h₀
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  filter_upwards [hb,hf] with t ht ht'
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul ht ht' (norm_nonneg _) hC

theorem small_parameter : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ ≤ 1 := by
  have hb : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball (0:ℝ) 1 := Metric.ball_mem_nhds _ one_pos
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with t ht
  exact le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using ht)

theorem Agrees.high (hn : k < n) (hC : 0 ≤ C)
    (hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖f t‖ ≤ C) :
    Agrees k (fun t => t^n * f t) (fun _ => 0) := by
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,small_parameter] with t ht ht'
  rw [sub_zero,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul ht (pow_le_pow_of_le_one (norm_nonneg _) ht' hn)
    (pow_nonneg (norm_nonneg _) _) hC

theorem Agrees.coefficients (he : Agrees k f g) {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hf : ∀ᶠ t : ℝ in 𝓝[≠] 0, F t = ↑(f t))
    (hg : ∀ᶠ t : ℝ in 𝓝[≠] 0, G t = ↑(g t)) :
    ∀ j ≤ k, coeff F j = coeff G j := by
  obtain ⟨C,_,hc⟩ := he
  intro j hj
  rw [← sub_eq_zero,← coeff_sub hF hG]
  refine Normalize.silent_coeff (hF.sub hG) (C := C) ?_ (Nat.lt_succ_of_le hj)
  filter_upwards [hf,hg,hc] with t ht ht' ht''
  rw [Pi.sub_apply,ht,ht',← Complex.ofReal_sub,Complex.norm_real]
  exact ht''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Approximation
end
