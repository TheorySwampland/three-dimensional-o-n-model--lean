module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two changes of source agree in the respective disk tubes.
The second comparison is made after inversion, so that both use
the same physical disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Real Set Metric
open Critical.Interaction (radius)
open Inversion (denominator denominator_pos)
open QFTInfra.Foundation (Point)
open Condition.Close (Along)
open Stress.Geometry (interaction_radius)

theorem radius_base (z : ℂ) : radius (Condition.Close.base z) = ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg z),Complex.sq_norm,Complex.normSq_apply,radius]
  simp [Fin.sum_univ_succ,Condition.Close.base,sq]

variable {s κ c Δ U l T : ℝ} {x : Point 2} {z : ℂ}

theorem tube (hs : 0 < s) (hs' : s ≤ 1) (hz : z ∈ ball (0:ℂ) 2)
    (hx : ‖x - Condition.Close.base z‖ ≤ 4*(s/16)) :
    -s ≤ axis x ∧ time x ≤ s ∧ radius x ^ 2 ≤ 64 := by
  have h₀ := (norm_le_pi_norm (x-Condition.Close.base z) 0).trans hx
  simp only [Pi.sub_apply,show Condition.Close.base z 0 = 0 from rfl,sub_zero,Real.norm_eq_abs] at h₀
  have ht : time x ≤ s := by
    rw [time,div_le_iff₀ (denominator_pos x)]
    exact le_trans (by linarith only [le_abs_self (x 0),h₀,hs] : x 0 ≤ s)
      (le_mul_of_one_le_right hs.le (denominator_one x))
  have h₁ : radius (x-Condition.Close.base z+Condition.Close.base z) ≤ radius (x-Condition.Close.base z) + radius (Condition.Close.base z) := by
    simp only [interaction_radius]
    exact Current.Multiple.radius_triangle _ _
  rw [sub_add_cancel,radius_base] at h₁
  rw [mem_ball_zero_iff] at hz
  have hr : radius x ≤ 2 + s/2 := by
    linarith only [h₁,hz,Collision.Ring.radius_le_two_norm (x-Condition.Close.base z),hx]
  have hr' : radius x ^ 2 ≤ 4 + 4*s := by
    have h₂ := pow_le_pow_left₀ (show 0 ≤ radius x from Real.sqrt_nonneg _) hr 2
    linarith only [h₂,mul_le_mul_of_nonneg_left hs' hs.le,hs]
  refine ⟨?_,ht,by linarith only [hr',hs']⟩
  rw [axis,le_div_iff₀ (denominator_pos x)]
  linarith only [hr',le_mul_of_one_le_right hs.le (denominator_one x)]

theorem cap_along (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hk : κ < 1) (hc : |c| ≤ κ) (hs : 0 < s)
    (hs' : s ≤ 1) (ht : 0 ≤ T) (hl : 0 < l) (hu : l*T ≤ U) :
    Along (ball 0 2) (s/16) (floor (3-Δ) l * T)
      (radial (3-Δ) U (cap (3-Δ) c)) (radial (3-Δ) U (bridge (3-Δ) c s)) := by
  intro z hz x _ hx
  obtain ⟨h₁,_,h₂⟩ := tube hs hs' hz hx
  have h := cap_bound (show 0 ≤ 3-Δ by linarith only [hΔ.2]) hk hc
  refine ⟨?_,h.lower hΔ ht hl hu h₂⟩
  simp only [radial,source,Function.comp_apply,bridge_cap hs h₁]

theorem rim_along (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hk : κ < 1) (hc : |c| ≤ κ) (hs : 0 < s)
    (hs' : s ≤ 1) (ht : 0 ≤ T) (hl : 0 < l) (hu : l*T ≤ U) :
    Along (ball 0 2) (s/16) (floor (3-Δ) l * T)
      (radial (3-Δ) U (reverse (bridge (3-Δ) c s))) (source (3-Δ) U (rim (3-Δ) c s)) := by
  intro z hz x _ hx
  obtain ⟨h₁,h₂,h₃⟩ := tube hs hs' hz hx
  have h := reverse_bound (show 0 ≤ 3-Δ by linarith only [hΔ.2]) hk hc s
  refine ⟨?_,h.lower hΔ ht hl hu h₃⟩
  simp only [radial,source,Function.comp_apply,rim_near hs h₁ h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
