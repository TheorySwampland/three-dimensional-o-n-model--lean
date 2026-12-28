module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Uniform same-site second Fourier coefficient for the aligned
exterior. The comparison holds even before increasing the outer box. -/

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
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Length.Arrival (four)

theorem all_volumes (h : Growth ν α C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d → ∀ N : ℕ, ∀ x : ↥(box N), x.val ∈ box (d/8) →
      four (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N)))
        none none (some x) (some x) 1 ≤ K * amplitude ν d := by
  obtain ⟨K,hK,hc⟩ := remote h Current.bounded_twist
  refine ⟨K,hK,fun d hd N x hx => ?_⟩
  have hsmall : ‖x.val‖ ≤ (d:ℝ)/2 := by
    refine (mem_box_norm.mp hx).trans ?_
    rw [le_div_iff₀ zero_lt_two]
    exact_mod_cast (show d/8*2 ≤ d by omega)
  have hfar (y : ↥(box N)) (hy : y ∈ outside (d+1) N) : (d:ℝ)/2 ≤ ‖y.val - x.val‖ := by
    have hy' : (d:ℝ) < ‖y.val‖ :=
      lt_of_not_ge fun hg => outside_iff.mp hy (mem_box_norm.mpr hg)
    have hn := norm_sub_le_norm_sub_add_norm_sub y.val x.val 0
    rw [sub_zero,sub_zero] at hn
    linarith
  have hx' : x ∉ outside (d+1) N := fun hy =>
    outside_iff.mp hy (Critical.Cut.box_subset (by omega : d/8 ≤ d) hx)
  have he := hc d hd N (outside (d+1) N) x hfar
  rwa [diagonal,oneRoot,ite_eq_right hx'] at he

theorem uniform {ν : State} {α C : ℝ} (h : Growth ν α C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ x : ↥(box N), x.val ∈ box (d/8) →
        four (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N)))
          none none (some x) (some x) 1 ≤ K * amplitude ν d := by
  obtain ⟨K,hK,hb⟩ := all_volumes h
  exact ⟨K,hK,fun d hd => Eventually.of_forall (hb d hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
