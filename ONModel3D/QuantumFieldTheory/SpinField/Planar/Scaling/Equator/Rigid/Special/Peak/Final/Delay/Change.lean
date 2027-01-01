module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Product
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Change the physical mark at fixed time and then integrate in the opposite order. -/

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

theorem rescale (F : Frame) (w : Window) (m σ L v : ℝ) :
    (∫ x, before F w m σ L (v,x)) = ∫ z, after F w m σ L (v,z) := by
  let f := fun z => after F w m σ L (v,z)
  have hi : (fun x => before F w m σ L (v,x)) =
      fun x => exp (3*v)*f (-(exp v) • x) := by
    funext x
    change before F w m σ L (v,x) = exp (3*v)*after F w m σ L (v,position v x)
    rw [before,after]
    by_cases hx : (v,x) ∈ tube m σ L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((pipe_iff m σ L v x).mpr hx)]
      dsimp only
      rw [← mul_assoc,← exp_add,show 3*v+3*v = 6*v by ring]
      rfl
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (pipe_iff m σ L v x).mp hx),mul_zero]
  rw [hi,integral_const_mul,Measure.integral_comp_smul,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],
    abs_inv,abs_pow,abs_neg,abs_of_pos (exp_pos _),smul_eq_mul,
    ← exp_natCast_mul]
  push_cast
  exact mul_inv_cancel_left₀ (exp_pos _).ne' _

theorem Cut.change (h : Cut m σ L) (hf : Joint F w σ) :
    (∫ x, start F w m σ L x) = ∫ z, finish F w m σ L z := by
  have hi := integral_integral_swap (f := fun v x => before F w m σ L (v,x))
    (h.before_integrable hf)
  have hj := integral_integral_swap (f := fun v z => after F w m σ L (v,z))
    (h.after_integrable hf)
  exact hi.symm.trans ((integral_congr_ae (.of_forall (rescale F w m σ L))).trans hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
