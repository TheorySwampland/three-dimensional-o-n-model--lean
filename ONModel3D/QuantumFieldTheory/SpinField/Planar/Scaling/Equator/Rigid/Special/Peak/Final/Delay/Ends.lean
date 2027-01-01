module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pay the two small changes of window by the integrable short and long powers. -/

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

def Cheap (m σ K H : ℝ) :=
  K*(1+σ)^(1/4:ℝ)*σ ≤ exp (m/20) ∧ 128*H*(1+σ)*(σ⁻¹)^2 ≤ exp (m/20)

theorem cheap (hm : 100000 ≤ m) (hσ : σ ∈ Icc (exp (-(m/1000))) (exp (m/1000)))
    (hk : Seam.Size (m/1000) K) (hh : Seam.Size (m/1000) H) : Cheap m σ K H := by
  have hp := (exp_pos _).trans_le hσ.1
  have ht := Seam.Size.of_nonneg hp.le hσ.2
  have hu := Seam.Size.one.add ht (e := m/500)
    (by linarith only [hm]) (by linarith only [hm])
  have hv := Seam.Size.of_nonneg (inv_pos.mpr hp).le
    ((inv_le_inv₀ hp (exp_pos _)).mpr hσ.1 |>.trans_eq
      (by rw [exp_neg,inv_inv] : (exp (-(m/1000)))⁻¹ = exp (m/1000)))
  have hw := Seam.Size.of_nonneg (by norm_num : 0 ≤ (128:ℝ))
    ((by linarith only [hm] : (128:ℝ) ≤ m/500+1).trans (add_one_le_exp _))
  have hi := Seam.Size.of_nonneg (by positivity : 0 ≤ (1+σ)^(1/4:ℝ))
    ((rpow_le_self_of_one_le (le_add_of_nonneg_right hp.le) (by norm_num)).trans hu.le)
  exact ⟨(((hk.mul hi).mul ht).grow (by linarith only [hm] : _ ≤ m/20)).le,
    ((((hw.mul hh).mul hu).mul (hv.nat 2)).grow
      (by push_cast; linarith only [hm] : _ ≤ m/20)).le⟩

theorem ends (hb : Band m n σ) (hk : 0 ≤ K) (hh : 0 ≤ H) (he : Cheap m σ K H)
    (hs : Small F w n σ K) (hl : Large F w n σ H)
    (hx : ‖x‖ ∈ Icc (exp (-n)) (exp m)) (ht : log (D σ x) ≤ 2*m)
    (hy : ‖x‖ ∉ Icc (exp (-(m/4))) (exp (m/4))) :
    |piece F w 0 σ x| ≤ exp (-(m/16))*weight ‖x‖ := by
  have hm := hb.large
  have hp := (exp_pos _).trans_le hx.1
  rw [weight]
  rcases lt_or_ge ‖x‖ (exp (-(m/4))) with hu|hu
  · have hq := hu.le.trans (exp_le_one_iff.mpr (by linarith only [hm]))
    rw [ite_eq_left hq]
    refine (hs.short hk hb.pos ⟨hx.1,hq⟩).trans ?_
    rw [show -(2:ℝ) = 3/4+ -(11/4) by norm_num,rpow_add hp,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul he.1
      (rpow_le_rpow hp.le hu.le (by norm_num : 0 ≤ (3/4:ℝ))) (by positivity)
      (exp_pos _).le).trans ?_) (by positivity)
    rw [← exp_mul,← exp_add,exp_le_exp]
    linarith only [hm]
  have hv : exp (m/4) < ‖x‖ := lt_of_not_ge (fun h => hy ⟨hu,h⟩)
  have hq := lt_of_le_of_lt (one_le_exp (by linarith only [hm] : 0 ≤ m/4)) hv
  rw [ite_eq_right (not_le.mpr hq)]
  refine (hl.tail hh hb.pos hq.le (by linarith only [hb.time.1,hm,ht])).trans ?_
  rw [show -(4:ℝ) = -(1/2)+ -(7/2) by norm_num,rpow_add hp,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul he.2
    (rpow_le_rpow_of_nonpos (exp_pos _) hv.le (by norm_num : -(1/2:ℝ) ≤ 0))
    (by positivity) (exp_pos _).le).trans ?_) (by positivity)
  rw [← exp_mul,← exp_add,exp_le_exp]
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
