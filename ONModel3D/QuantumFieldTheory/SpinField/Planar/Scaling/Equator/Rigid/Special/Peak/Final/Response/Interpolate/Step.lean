module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Each divided difference remains approximable by series at
a finite new exponent. Smaller slots pay for the differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

open Interpolate (Increment Controlled forward)

theorem estimate (h : Interpolate.Increment K f)
    (hf : Tendsto (shift f A) (𝓝[>] 0) (𝓝 A)) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    |shift f A t| ≤ K := by
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/2)) : |shift f A x| ≤ K := by
    rw [shift,ite_eq_right hx.1.ne',abs_div,abs_of_pos (half_pos hx.1),div_le_iff₀ (half_pos hx.1)]
    exact h _ ⟨(half_pos hx.1).le,by linarith only [hx.2]⟩
  rcases ht.1.eq_or_lt with h₀|hp
  · subst t
    rw [shift,ite_eq_left rfl]
    exact le_of_tendsto hf.abs (mem_of_superset (Ioc_mem_nhdsGT (by norm_num :
      (0:ℝ)<1/2)) fun _ hx => he _ hx)
  exact he t ⟨hp,ht.2⟩

theorem slot_error (hp : 0 < p) :
    ∃ H ≥ (1:ℝ), ∀ {C r : ℝ} {f g : ℝ → ℝ}, 0 ≤ C → r ∈ Ioc (0:ℝ) 1 →
      Controlled C p f → Interpolate.Slot C p r f g →
      Interpolate.Increment (H*C*r^(1/2:ℝ)) (fun t => f t - g t) := by
  let e : ℝ := 1 / (2 * (p+1))
  have he : e ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by unfold e; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  obtain ⟨H,hH,h⟩ := Interpolate.forward hp he
  refine ⟨2*H,by linarith,?_⟩
  intro C r f g hC hr hf hg
  have hr₀ := hr.1
  have hp' : 1 ≤ r^(-p) := one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr hp.le)
  have hh : 0 ≤ r^(-p) := zero_le_one.trans hp'
  have hD : r^(p+1) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,rpow_le_one hr.1.le hr.2 (by positivity)⟩
  have hr' : r^(-p) * (r^(p+1))^(1-e) = r^(1/2:ℝ) := by
    rw [← rpow_mul hr₀.le,← rpow_add hr₀]
    congr 1
    unfold e
    field_simp
    ring
  rw [← hr',show 2*H*C*(r^(-p)*(r^(p+1))^(1-e)) =
    H*(2*C*r^(-p))*(r^(p+1))^(1-e) by ring]
  refine h (by positivity) hD ?_ ?_
  · intro u hu
    obtain ⟨v,hv,hf'⟩ := hf u hu
    have hu' : 1 ≤ u^(-p) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos hu.1 hu.2 (neg_nonpos.mpr hp.le)
    have h₁ := mul_le_mul_of_nonneg_left hp' hC
    have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hu')
    have h₃ := le_mul_of_one_le_right (mul_nonneg hC hh) hu'
    refine ⟨_,(hv.sub hg.1).mono (by linarith),fun t ht => ?_⟩
    rw [sub_sub_sub_cancel_right]
    exact (hf' t ht).trans (mul_le_mul_of_nonneg_right (by linarith) hu.1.le)
  intro t ht
  rw [abs_sub_comm, mul_assoc (2*C),← rpow_add hr₀,neg_add_cancel_left,rpow_one]
  exact (hg.2 t ht).trans (mul_le_mul_of_nonneg_right (by linarith) hr.1.le)

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
