module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Tip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Charge the entire exterior by a single shell separation and the radial gain of the delay. -/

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

variable {L c u : ℝ} {z : Point 2}

variable {J W η U : ℝ}

def Away (F : Frame) (w : Window) (m σ L W : ℝ) :=
  ∀ y : Point 2, ‖y‖ ∈ Icc (L/4) (exp m) → ∀ v ∈ Icc 0 (log (D σ y)),
    |Seam.k F w v σ y| ≤ W*(1+‖y‖)^(-(4:ℝ))

theorem slow_length (hσ : σ ∈ Ioc (0:ℝ) 1) (x : Point 2) :
    log (D σ x) ≤ 4*‖x‖^(1/2:ℝ) := by
  have hp := Q_nonneg hσ.1.le x
  have hh := (mul_le_of_le_one_left (quadratic_nonneg x) hσ.2).trans (quadratic_norm x)
  have hi := log_le_sub_one_of_pos (rpow_pos_of_pos (D_pos hσ.1.le x) (1/4:ℝ))
  rw [Real.log_rpow (D_pos hσ.1.le x)] at hi
  have he := Real.rpow_add_le_add_rpow zero_le_one hp (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  rw [one_rpow] at he
  have hj := rpow_le_rpow hp hh (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← rpow_natCast,← rpow_mul (norm_nonneg _),
    show ((2:ℕ):ℝ)*(1/4) = 1/2 by norm_num] at hj
  unfold D at hi ⊢
  linarith only [hi,he,hj]

theorem Cut.outer (h : Cut m σ L) (hf : Joint F w σ) (hσ : σ ≤ 1)
    (hw : 0 ≤ W) (hs : Away F w m σ L W) (hx : exp (-(m/8)) < ‖x‖) :
    |slice F w m 0 σ x-start F w m σ L x| ≤ 4*W*weight ‖x‖ := by
  have hm := h.band.large
  have hp := h.band.pos
  have hz := (exp_pos _).trans hx
  have hi := h.miss_bound hf x (C := W*(1+‖x‖)^(-(4:ℝ))) (by positivity) (by
    intro v hv hh
    obtain ⟨he,ht⟩ := (h.bounds hv).2 hh
    have hr := (h.band.support he).2.trans (exp_le_exp.mpr (by linarith only [hm] :
      4*m/5 ≤ m))
    exact hs x ⟨ht.resolve_left (not_le.mpr hx),hr⟩ v ⟨hv.1.le,hv.2⟩)
  refine hi.trans ((mul_le_mul_of_nonneg_left (slow_length ⟨hp,hσ⟩ x) (by positivity)).trans ?_)
  have hh : (1+‖x‖)^(-(4:ℝ))*‖x‖^(1/2:ℝ) ≤ weight ‖x‖ := by
    rw [weight]
    split
    · rename_i ht
      refine (mul_le_of_le_one_left (by positivity) (rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right hz.le) (by norm_num))).trans ?_
      exact (rpow_le_one hz.le ht (by norm_num)).trans
        (one_le_rpow_of_pos_of_le_one_of_nonpos hz ht (by norm_num))
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hz
      (le_add_of_nonneg_left zero_le_one) (by norm_num : -(4:ℝ) ≤ 0)) (by positivity)).trans_eq ?_
    rw [← rpow_add hz]
    norm_num
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hh (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
