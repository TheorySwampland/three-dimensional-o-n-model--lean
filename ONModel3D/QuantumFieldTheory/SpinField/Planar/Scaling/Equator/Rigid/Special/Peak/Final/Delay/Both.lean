module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Neighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Return to the true delay by summing the two missed regions with the interior contribution. -/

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

theorem Cut.both (h : Cut m σ L) (hf : Joint F w σ) (hσ : σ ≤ 1)
    (hk : 0 ≤ K) (hs : Small F w m σ K) (hw : 0 ≤ W) (hi : Away F w m σ L W) :
    |Seam.B F w m 0 σ - ∫ x, start F w m σ L x| ≤
      (2*K*σ*exp (-(m/16))+4*W)*mass := by
  rw [total,← integral_sub (hf.integrable h.band 0) (h.start_integrable hf)]
  apply weigh
  intro x hx
  have hp := h.band.pos
  have hh := weight_nonneg x
  rw [add_mul]
  rcases le_or_gt ‖x‖ (exp (-(m/8))) with he|he
  · exact (h.tip hf hσ hs hk hx he).trans (le_add_of_nonneg_right (by positivity))
  exact (h.outer hf hσ hw hi he).trans (le_add_of_nonneg_left (by positivity))

def bill (K C : ℝ) := (2*K+4+remainder C)*mass

theorem bill_nonneg (hk : 0 ≤ K) (hc : 0 ≤ C) : 0 ≤ bill K C :=
  mul_nonneg (add_nonneg (by positivity) (remainder_nonneg hc)) mass_nonneg

def delay (F : Frame) (w : Window) (m : ℝ) := Seam.B F w m 0

theorem Control.integral (h : Control F w m σ L a η C)
    (hf : Joint F w σ) (h₀ : Joint F w 0) (hσ : σ ≤ 1)
    (hk : 0 ≤ K) (hs : Small F w m σ (K*a)) (hi : Away F w m σ L (a*σ*fade t))
    (hm : 12*t ≤ m) (hη : η*L^6 ≤ fade t) :
    |delay F w m σ - σ*coefficient F w m L| ≤ bill K C*a*fade t*σ := by
  have ha := h.amount
  have hp := h.cut.band.pos
  have ht := fade_pos t
  have hr := remainder_nonneg h.price
  have hu := h.cut.both hf hσ (mul_nonneg hk ha) hs (by positivity) hi
  have hv := h.integrate hf h₀
  have hx : exp (-(m/16)) ≤ fade t := exp_le_exp.mpr (by linarith only [hm])
  refine (abs_sub_le _ _ _).trans ((add_le_add hu hv).trans ?_)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 2*(K*a)*σ)) mass_nonneg
  have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη
    (by positivity : 0 ≤ remainder C*a*σ)) mass_nonneg
  unfold bill
  linarith only [hh,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
