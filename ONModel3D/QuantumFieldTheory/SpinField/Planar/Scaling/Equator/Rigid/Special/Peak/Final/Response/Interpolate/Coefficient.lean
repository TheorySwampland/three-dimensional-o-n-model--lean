module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Continue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover an arbitrary real Taylor coefficient from common
one-sided approximants, with an arbitrarily small power loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

open Interpolate (Controlled forward)

theorem coefficient (n : ℕ) (hp : 0 < p) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ H ≥ (1:ℝ), ∀ {C D : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ},
      0 ≤ C → D ∈ Ioc (0:ℝ) 1 → Controlled C p f →
      (∀ t ∈ Icc (0:ℝ) (1/2), |f t| ≤ C*D) →
      Order n f a → |a n| ≤ H*C*D^(1-ε) := by
  induction n generalizing p ε with
  | zero =>
    refine ⟨1,le_rfl,fun hC hD _ hb ha => ?_⟩
    rw [← ha.1,one_mul]
    exact (hb 0 ⟨le_rfl,by norm_num⟩).trans (mul_le_mul_of_nonneg_left
      ((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_ge hD.1 hD.2
        (sub_le_self _ he.1.le))) hC)
  | succ n ih =>
    have hε : ε/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos he.1,by linarith only [he.2]⟩
    obtain ⟨L,hL,hl⟩ := ih (p := 2*p) (by positivity) hε
    obtain ⟨A,hA,ha⟩ := continue_control hp
    obtain ⟨B,hB,hb⟩ := Interpolate.forward hp hε
    let U := max A B
    have hu : 1 ≤ U := hA.trans (le_max_left ..)
    refine ⟨L*U*2^n,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hL hu) (one_le_pow₀ (by norm_num)),?_⟩
    intro C D f a hc hd hf hg hx
    have hd' := hd.1
    have hw := hx.next
    have ht : Tendsto (shift f (a 1)) (𝓝[>] 0) (𝓝 (a 1)) := by
      simpa only [shift,ite_true] using hw.limit
    have hh := hb hc hd hf hg
    have hv : D^(1-ε/2) ∈ Ioc (0:ℝ) 1 :=
      ⟨by positivity,rpow_le_one hd.1.le hd.2 (sub_nonneg.mpr hε.2.le)⟩
    have h₁ : A*C ≤ U*C := mul_le_mul_of_nonneg_right (le_max_left ..) hc
    have h₂ : B*C ≤ U*C := mul_le_mul_of_nonneg_right (le_max_right ..) hc
    have ht' : Controlled (U*C) (2*p) (shift f (a 1)) := by
      intro t hy
      obtain ⟨g,hj,hk⟩ := ha hc hf ht t hy
      exact ⟨_,hj.mono (mul_le_mul_of_nonneg_right h₁ (rpow_nonneg hy.1.le _)),
        fun z hz => (hk z hz).trans (mul_le_mul_of_nonneg_right h₁ hy.1.le)⟩
    have hr := hl (mul_nonneg (zero_le_one.trans hu) hc) hv ht'
      (fun t hy => (estimate hh ht hy).trans (mul_le_mul_of_nonneg_right h₂ hv.1.le)) hw
    rw [tail,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_le_iff₀ (by positivity),
      ← rpow_mul hd.1.le] at hr
    have hlow := rpow_le_rpow_of_exponent_ge hd.1 hd.2 (show
      1-ε ≤ (1-ε/2)*(1-ε/2) by nlinarith [sq_nonneg ε])
    exact hr.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow
      (mul_nonneg (zero_le_one.trans hL) (mul_nonneg (zero_le_one.trans hu) hc)))
      (by positivity)).trans_eq (by ring))

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
