module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Continue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Delete the leading term of the quotient without dividing the analytic
approximants. Only the denominator at the origin needs a lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

open Interpolate (Controlled)

theorem origin (h : Controlled C p f) : |f 0| ≤ 2*C := by
  obtain ⟨g,⟨c,hc,ht⟩,he⟩ := h 1 ⟨one_pos,le_rfl⟩
  have hg := hc 0
  rw [← Source.Expansion.at_zero ht,one_rpow,mul_one] at hg
  have hm := he 0 ⟨le_rfl,by norm_num⟩
  rw [abs_sub_comm,mul_one] at hm
  have hd := abs_sub_le (f 0) (g 0) 0
  rw [sub_zero,sub_zero] at hd
  linarith

theorem shift_product (h₀ : g 0 = 1) (A B : ℝ) (t : ℝ) :
    shift (fun x => f x*g x) (A + f 0*B) t =
      shift f A t * g (t/2) + f 0 * shift g B t := by
  by_cases ht : t = 0
  · simp [ht,shift,h₀]
  simp only [shift,ite_eq_right ht,h₀]
  field_simp
  ring

theorem remove (hp : 0 < p) (hK : 0 ≤ K) :
    ∃ H ≥ (1:ℝ), ∀ {C A : ℝ} {f g : ℝ → ℝ}, 0 ≤ C → Series K g → g 0 = 1 →
      Controlled C p (fun x => f x * g x) →
      Tendsto (shift f A) (𝓝[>] 0) (𝓝 A) →
      Controlled (H*C) (2*p) (fun t => shift f A t * g (t/2)) := by
  obtain ⟨H,hH,h⟩ := continue_control hp
  refine ⟨H+2*K,by linarith,?_⟩
  intro C A f g hC hg h₀ hf ha
  obtain ⟨B,hb,hB⟩ := series_shift hg
  have hu : Tendsto (fun x : ℝ => g (x/2)) (𝓝[>] 0) (𝓝 1) := by
    have hm := hg.narrow.differentiableAt.continuousAt.tendsto
    simpa only [zero_div,h₀] using hm.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hv := (ha.mul hu).add (hB.const_mul (f 0))
  rw [mul_one] at hv
  have hd := h hC hf (hv.congr' (.of_forall (fun x => (shift_product h₀ A B x).symm)))
  intro r hr
  obtain ⟨w,hw,he⟩ := hd r hr
  refine ⟨_,(hw.sub (hb.scale (f 0))).mono ?_,fun t ht => ?_⟩
  · have hm := origin hf
    rw [h₀,mul_one] at hm
    have hr' : 1 ≤ r^(-(2*p)) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (by linarith)
    rw [add_mul,add_mul]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ (2*C)*K := mul_le_mul_of_nonneg_right hm hK
      _ = 2*K*C := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hr'
  rw [sub_right_comm,← sub_add_eq_sub_sub,← shift_product h₀]
  exact (he t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hC) hr.1.le)

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
