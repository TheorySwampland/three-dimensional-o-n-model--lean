module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Magnitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Combine both cutoff estimates without removing the amplitude of the actual visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

def rough (K H c : ℝ) := (2*K+128*H*(c⁻¹)^2)*mass

theorem rough_nonneg (hk : 0 ≤ K) (hh : 0 ≤ H) (c : ℝ) : 0 ≤ rough K H c :=
  mul_nonneg (by positivity) mass_nonneg

theorem Large.weighted (h : Large F w n σ C) (hc : 0 ≤ C) (hσ : 0 < σ)
    (hx : 1 < ‖x‖) (ht : log (D σ x) ≤ 4*n) {c : ℝ} (hp : 0 < c) (he : c ≤ σ) :
    |piece F w 0 σ x| ≤ 128*C*(c⁻¹)^2*(1+σ)*weight ‖x‖ := by
  rw [weight,ite_eq_right (not_le.mpr hx),mul_right_comm (128*C)]
  refine (h.tail hc hσ hx.le ht).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hσ hp).mpr he) 2) (by positivity)
  exact rpow_le_rpow_of_exponent_le hx.le (by norm_num)

theorem baseline (h : Band n n σ) (hk : 0 ≤ K) (hh : 0 ≤ H) (ha : 0 ≤ a)
    (hs : Small F w n σ (K*a)) (hl : Large F w n σ (H*a))
    {c : ℝ} (hp : 0 < c) (he : c ≤ σ) :
    |Seam.B F w n 0 σ| ≤ rough K H c*a*(1+σ) := by
  have hσ := h.pos
  rw [total,rough,show (2*K+128*H*(c⁻¹)^2)*mass*a*(1+σ) =
    (2*(K*a)*(1+σ) + 128*(H*a)*(c⁻¹)^2*(1+σ))*mass by ring]
  apply weigh
  intro x _
  have hw := weight_nonneg x
  by_cases hx : mask n σ x = 0
  · rw [slice,hx,zero_mul,abs_zero]
    positivity
  rw [slice,abs_mul,abs_of_nonneg (mask_mem ..).1,add_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mask_mem ..).2).trans ?_
  rcases le_or_gt ‖x‖ 1 with hv|hv
  · have hu : exp (-n) ≤ ‖x‖ :=
      (exp_le_exp.mpr (by linarith only [h.large])).trans (h.support hx).1
    exact (hs.weighted (by positivity) hσ ⟨hu,hv⟩).trans (le_add_of_nonneg_right (by positivity))
  have ht := (h.interval hx).2.trans (by linarith only [h.large] : n ≤ 4*n)
  exact (hl.weighted (by positivity) hσ hv ht hp he).trans (le_add_of_nonneg_left (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
