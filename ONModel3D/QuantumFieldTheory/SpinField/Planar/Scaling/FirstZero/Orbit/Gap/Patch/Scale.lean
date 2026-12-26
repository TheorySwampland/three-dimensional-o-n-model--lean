module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General

/-! Repeated quartering controls any fixed contraction of the price.
At a returning radius one constant then compares the contracted patch
both with its own two-point values and with the original short edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Collision Filter QFTInfra.Foundation

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {α : ℝ}

namespace Collision.Ring

theorem Control.contract (h : Control ν z Γ) (ha : 0 < α) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {r s : ℝ}, 0 < r → α*r ≤ s → Γ.rate s ≤ D * Γ.rate r := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/4 : ℝ) < 1)
  refine ⟨(16:ℝ)^n,one_le_pow₀ (by norm_num),?_⟩
  intro r s hr hs
  refine (h.anti (by positivity : 0 < (1/4:ℝ)^n * r)
    ((mul_le_mul_of_nonneg_right hn.le hr.le).trans hs)).trans ?_
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, show (1/4:ℝ) * ((1/4)^n * r) =
      (1/4)^n * r / 4 by ring]
    exact (h.quarter (by positivity)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end Collision.Ring

namespace FirstZero.Orbit.Gap

variable {S : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}

theorem patch_scale_at (h : SelectedAt ν S z μ Γ q) (ha : 0 < α) (ha' : α ≤ 1/8) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2,
      r/2 ≤ ‖v‖ → ‖v‖ ≤ 2*r →
      Γ.Comparable (α*‖v‖) C ∧ Γ.rate (α*‖v‖) ≤ C * Γ.kernel 0 v := by
  obtain ⟨D,hD,hd⟩ := h.control.contract (half_pos ha)
  obtain ⟨K,hK,hk⟩ := h.inward 4 (by norm_num)
  have hK₀ : 0 ≤ K := by linarith only [hK]
  refine ⟨D*K,hK.trans (le_mul_of_one_le_left hK₀ hD),?_⟩
  filter_upwards [q.radial_pos,hk] with r hr hprice v hv hv'
  have hlo : α/2*r ≤ α*‖v‖ := by
    rw [show α/2*r = α*(r/2) by ring]
    exact mul_le_mul_of_nonneg_left hv ha.le
  have hhi : α*‖v‖ ≤ r :=
    (mul_le_mul_of_nonneg_right ha' (norm_nonneg v)).trans (by linarith only [hr,hv'])
  have bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 4*r) :
      Γ.rate (α*‖v‖) ≤ D*K * Γ.radial s := by
    rw [mul_assoc]
    exact (hd hr hlo).trans (mul_le_mul_of_nonneg_left
      (hprice.trans (mul_le_mul_of_nonneg_left (h.control.decrease hs hs') hK₀))
      (zero_le_one.trans hD))
  refine ⟨fun hs ht => bound hs (ht.trans (by linarith only [hhi])),?_⟩
  have hn : v ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le hv)
  refine bound (radius_pos (sub_ne_zero.mpr hn.symm)) ((Ring.radius_le_two_norm _).trans ?_)
  rw [zero_sub,norm_neg]
  linarith only [hv']

end FirstZero.Orbit.Gap
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
