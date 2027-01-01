module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Average the matched-time comparison against a common window in the spatial variable. -/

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

theorem gain (h : 100 ≤ m) (hx : ‖x‖ ∈ Icc (exp (-m)) (exp m)) :
    exp (-(4*m)) ≤ weight ‖x‖ := by
  have hp := (exp_pos _).trans_le hx.1
  rw [weight]
  split
  · rename_i he
    exact (exp_le_one_iff.mpr (by linarith only [h] : -(4*m) ≤ 0)).trans
      (one_le_rpow_of_pos_of_le_one_of_nonpos hp he (by norm_num))
  refine le_trans ?_ (rpow_le_rpow_of_nonpos hp hx.2 (by norm_num : -(7/2:ℝ) ≤ 0))
  rw [← exp_mul,exp_le_exp]
  linarith only [h]

theorem paired_piece (h : Seam.Matched F G w w' m)
    (hb : Band m m σ) (hf : Joint F w σ) (hg : Joint G w' σ)
    (hx : mask m σ x ≠ 0) :
    |piece F w 1 σ x - piece G w' 0 σ x| ≤ exp (-(m/16))*weight ‖x‖ := by
  have hm := hb.large
  have ht := hb.interval hx
  obtain ⟨hx₁,hx₂⟩ := hb.support hx
  have hu : ‖x‖ ∈ Icc (exp (-m)) (exp m) :=
    ⟨(exp_le_exp.mpr (by linarith only [hm])).trans hx₁,
      hx₂.trans (exp_le_exp.mpr (by linarith only [hm]))⟩
  have hs : σ ∈ Icc (exp (-m)) (exp m) :=
    ⟨(exp_le_exp.mpr (by linarith only [hm])).trans hb.curve.1,
      hb.curve.2.trans (exp_le_exp.mpr (by linarith only [hm]))⟩
  unfold piece
  rw [← intervalIntegral.integral_sub ((hf.path x 1).intervalIntegrable ..)
    ((hg.path x 0).intervalIntegrable ..)]
  have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) (log (D σ x))) :
      |Seam.k F w (v+1) σ x - Seam.k G w' (v+0) σ x| ≤ exp (-(40*m)) := by
    rw [add_zero]
    exact (h σ hs v ⟨hv.1,hv.2.trans (by linarith only [ht.2,hm])⟩).2 x hu
  refine (duration_bound ht.1 hd).trans ?_
  have hi := ht.2.trans (by linarith only [add_one_le_exp m] : m ≤ exp m)
  refine (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (gain hm hu) (exp_pos _).le))
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
