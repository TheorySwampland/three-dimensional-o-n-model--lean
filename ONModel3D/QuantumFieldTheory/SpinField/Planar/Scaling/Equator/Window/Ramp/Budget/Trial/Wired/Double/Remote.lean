module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Radius
import Mathlib.Tactic.Linarith

/-! A centered clearance bound for any collection of remote hard
pins. The physical radius need not be a record radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Length Thermal.Length.Weak
open Plan.Scale

variable {ν : State} {α C : ℝ} {s d : ℕ}
open Thermal.Length.Weak.Exterior (arm arm_pos rim)
open Thermal.Ring (identify patches)
open Thermal.Ring.Patch (oneRoot)
open Critical (mem_box_norm)
open Stress.Fixed.Construction.WallGate (exteriorPin)

theorem remote (h : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 0 < H ∧ ∀ d : ℕ, 1 ≤ d →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (x : ↥(box N)),
      (∀ y ∈ S, (d:ℝ) / 2 ≤ ‖y.val - x.val‖) →
      diagonal (freeGraph betaChi_pos.le (box N)) S x ≤ H * amplitude ν d := by
  obtain ⟨K,hK,B,hB,hp⟩ := peak h ht
  let L := 16 * K
  have hL : 1 ≤ L := by unfold L; omega
  obtain ⟨A,hA,hr⟩ := radius_bound ht hL
  let W := max (L:ℝ) A
  let U := max B (amplitude ν 1)⁻¹
  have hU : 0 < U := lt_max_of_lt_left hB
  have hW : 0 < W := lt_max_of_lt_right hA
  have hC := h.constant_pos
  refine ⟨U*(C*W^2),by positivity,fun d hd N S x hx => ?_⟩
  have hb := amplitude_pos h.free 1
  rw [mul_assoc]
  have low (hle : (d:ℝ)/↑(1:ℕ) ≤ W) :
      diagonal (freeGraph betaChi_pos.le (box N)) S x ≤ U * (C * W^2 * amplitude ν d) := by
    refine (diagonal_le_one ..).trans ?_
    rw [← inv_mul_cancel₀ hb.ne']
    exact mul_le_mul (le_max_right _ _) (comparable h le_rfl hd hle) hb.le hU.le
  by_cases hge : L ≤ d
  · obtain ⟨i,hpeak,hi,hq⟩ := Weak.pick ⟨betaChi_pos,le_rfl⟩ hL hge
    have hsi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
    have his := (Nat.le_mul_of_pos_left _ hL).trans hi
    have hle := (hr (2^i) d hsi his hq).trans (le_max_right (L:ℝ) A)
    cases i with
    | zero => rw [pow_zero] at hle; exact low hle
    | succ j =>
      refine (hp j hpeak N S x ?_).trans (mul_le_mul (le_max_left _ _)
        (comparable h hsi his hle) (amplitude_pos h.free _).le hU.le)
      intro y hy
      refine le_trans ?_ (hx y hy)
      rw [le_div_iff₀ zero_lt_two]
      exact_mod_cast (show K * (8*2^(j+1)) * 2 ≤ d from
        (show K * (8*2^(j+1)) * 2 = L*2^(j+1) by unfold L; ring).trans_le hi)
  apply low
  rw [Nat.cast_one,div_one]
  exact (Nat.cast_le.mpr (le_of_not_ge hge)).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
