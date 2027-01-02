module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Affine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bound derivatives on a smaller ball by single-coordinate
differences. Only indices in the actual support contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    {f : (I → U) → W} {D : (I → U) → (I → U) →L[ℝ] W}

open Filter
open scoped Topology

theorem bounded (hf : Separate f) (hs : Depends s f)
    (hd : ∀ x, HasFDerivAt f (D x) x) (hR : 0 < R) (hB : 0 ≤ B)
    (h : ∀ y, ‖y‖ ≤ r+R → ‖f y‖ ≤ B) (x : I → U) (hx : ‖x‖ ≤ r) :
    ‖D x‖ ≤ s.card * (2*B/R) := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy => ?_
  have he : D x y = ∑ i ∈ s, D x (Pi.single i (y i)) := by
    rw [← map_sum]
    refine hs.direction hd x _ _ fun i hi => ?_
    rw [Finset.sum_apply,sum_eq_single_of_mem i hi,Pi.single_eq_same]
    exact fun j _ hj => Pi.single_eq_of_ne hj.symm _
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 2*B/R) ?_).trans_eq
    (by rw [sum_const,nsmul_eq_mul]))
  intro i _
  let z : I → U := Pi.single i (y i)
  have hz : ‖z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    by_cases hj : j = i
    · subst j
      simp only [z,Pi.single_eq_same]
      exact (norm_le_pi_norm y i).trans hy.le
    simp only [z,Pi.single_eq_of_ne hj,norm_zero]
    exact zero_le_one
  have ht : ‖x+R • z‖ ≤ r+R :=
    (norm_add_le ..).trans (add_le_add hx (by
      rw [norm_smul,Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hz))
  have hh : R • D x z = f (x+R • z)-f x := by
    unfold z
    rw [hf.single hd x i,hf x i,add_sub_cancel_left]
  rw [le_div_iff₀ hR,mul_comm]
  change R * ‖D x z‖ ≤ _
  rw [← Real.norm_of_nonneg hR.le,← norm_smul,hh,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ ht) (h _ (hx.trans
    (le_add_of_nonneg_right hR.le))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
