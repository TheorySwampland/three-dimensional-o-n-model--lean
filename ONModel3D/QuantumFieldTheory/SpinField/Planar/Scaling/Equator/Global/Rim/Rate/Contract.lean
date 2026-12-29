module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One expansion of the narrow opening, with a common bound on the
quarter-power ratio up to twice the current radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real

variable {F : ℝ → ℝ → ℝ → ℝ} {κ c C D q₀ L U r q : ℝ}

/-- Use the old estimate on all smaller squares at once. This includes
every scale of the side cuts, independently of the last occupied scale. -/
theorem contract (hk : 1/8 ≤ κ) (hc : 0 < c) (hu : c ≤ 1) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hqc : 2*q₀ ≤ c) (ho : Ordered F) (he : Expansion F κ c C D q₀)
    (hr : 0 < r) (hq : 0 < q) (hl : q ≤ q₀) (hU : 0 ≤ U)
    (hL : q*(1+|log q|) ≤ L*q^(1/4:ℝ))
    (h : ∀ u v : ℝ, 0 < u → u ≤ 2*r → 0 < v → v ≤ q₀ →
      F u (u/8) (v*u) ≤ U*v^(1/4:ℝ)) :
    F r (r/8) (q*r) ≤ (factor c C L q₀*U + C*L*D)*q^(1/4:ℝ) := by
  have hs : q₀ ≤ 1 := by linarith only [hqc,hu]
  have ht : 0 < q₀ := hq.trans_le hl
  have hw : r/8 ≤ κ*r := by
    rw [show r/8 = 1/8*r by ring]
    exact mul_le_mul_of_nonneg_right hk hr.le
  have hmain := he r (r/8) q (U*q₀^(1/4:ℝ)) hr (by positivity) hw hq hl (by positivity)
    (fun u hp ha => h u q₀ hp (by linarith only [ha,hr]) ht le_rfl)
  have hfirst : F (2*r) (r/8) (q*r) ≤ U*((1/2:ℝ)^(1/4:ℝ)*q^(1/4:ℝ)) := by
    have h' := h (2*r) (1/2*q) (by positivity) le_rfl (by positivity)
      (by linarith only [hq,hl])
    rw [show 1/2*q*(2*r)=q*r by ring,mul_rpow (by norm_num) hq.le] at h'
    exact (ho _ _ _ _ _ (by positivity) (by positivity) (by linarith only [hr])
      (by linarith only [hr]) (by positivity) le_rfl
      (mul_le_mul_of_nonneg_right ((hl.trans hs).trans one_le_two) hr.le)).trans h'
  have htip : F (c*r) (c*r/8) (2*q^2*r) ≤
      U*((2/c)^(1/4:ℝ)*q₀^(1/4:ℝ)*q^(1/4:ℝ)) := by
    have h' := h (c*r) (2/c*q^2) (by positivity)
      (mul_le_mul_of_nonneg_right (hu.trans one_le_two) hr.le) (by positivity)
      (tip_ratio hc hq hl hqc)
    rw [tip_scale hc] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (tip_power hc hq hl) hU)
  have hside := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC)
    (show 0 ≤ D + U*q₀^(1/4:ℝ) by positivity)
  rw [← mul_assoc C q] at hside
  apply hmain.trans
  apply le_trans (add_le_add (add_le_add hfirst (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans htip) (by norm_num : (0:ℝ) ≤ 4))) hside)
  unfold factor
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
