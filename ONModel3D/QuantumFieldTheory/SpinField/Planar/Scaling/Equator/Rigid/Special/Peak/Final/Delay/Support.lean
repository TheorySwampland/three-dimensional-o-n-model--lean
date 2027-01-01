module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the active interval simultaneously for the two adjacent windows. -/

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

namespace Band

variable (h : Band m n σ)
include h

theorem support (hx : mask n σ x ≠ 0) :
    ‖x‖ ∈ Icc (exp (-(4*m/5))) (exp (4*m/5)) := by
  obtain ⟨ha,hb⟩ := active h.pos.le hx
  have hm := h.large
  have hn := h.time.2
  constructor
  · by_contra! he
    have hi := mul_le_mul h.curve.2 ((quadratic_norm x).trans
      (pow_le_pow_left₀ (norm_nonneg _) he.le 2)) (quadratic_nonneg _) (exp_pos _).le
    have hj : exp (m/100)*exp (-(4*m/5))^2 < exp (-n) := by
      rw [← exp_natCast_mul,← exp_add,exp_lt_exp]
      push_cast
      linarith only [hm,hn]
    exact hj.not_ge (ha.trans hi)
  have hc : Q σ x ≤ exp n := (le_add_of_nonneg_left zero_le_one).trans hb
  have hd := mul_le_mul h.curve.1 (quadratic_lower x) (sq_nonneg _) h.pos.le
  have hh : 4 ≤ exp (m/10) := by linarith only [hm,add_one_le_exp (m/10)]
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (-(m/100)))
  refine hd.trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul hh hc (Q_nonneg h.pos.le x) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [hm,hn]

theorem interval (hx : mask n σ x ≠ 0) :
    log (D σ x) ∈ Icc (0:ℝ) n := by
  have hi := h.pos.le
  exact ⟨log_nonneg (le_add_of_nonneg_right (Q_nonneg hi _)),
    (log_le_iff_le_exp (D_pos hi _)).mpr (active hi hx).2⟩

omit h in
theorem diagonal (hm : 100 ≤ m) (hc : σ ∈ Icc (exp (-(m/100))) (exp (m/100))) :
    Band m m σ := by
  exact ⟨hm,⟨by linarith only [hm],by linarith only [hm]⟩,hc⟩

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
