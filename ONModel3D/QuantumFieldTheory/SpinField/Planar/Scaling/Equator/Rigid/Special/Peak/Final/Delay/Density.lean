module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Support
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use one integrable density for the short and long ends of the physical annulus. -/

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

def weight (r : ℝ) := if r ≤ 1 then r^(-(11/4:ℝ)) else r^(-(7/2:ℝ))

def mass := ∫ x : Point 2, weight ‖x‖

theorem weight_nonneg (x : Point 2) : 0 ≤ weight ‖x‖ := by
  unfold weight
  split <;> positivity

theorem mass_nonneg : 0 ≤ mass := integral_nonneg weight_nonneg

theorem weight_integrable : Integrable (fun x : Point 2 => weight ‖x‖) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integrable_fun_norm_addHaar (volume : Measure (Point 2)) (f := weight)]
  simp only [hd,Nat.reduceSub,smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun r : ℝ => r^(-(3/4:ℝ))) (Ioc 0 1) :=
      Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num))
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [weight,ite_eq_left hr.2,← rpow_natCast,← rpow_add hr.1]
    norm_num
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) one_pos
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [weight,ite_eq_right (not_le.mpr hr),← rpow_natCast,← rpow_add (one_pos.trans hr)]
  norm_num

theorem weigh {f : Point 2 → ℝ} (hf : ∀ x, 0 < ‖x‖ → |f x| ≤ C*weight ‖x‖) :
    |∫ x, f x| ≤ C*mass := by
  rw [← Real.norm_eq_abs,mass,← integral_const_mul]
  refine norm_integral_le_of_norm_le (weight_integrable.const_mul _) ?_
  filter_upwards [(volume : Measure (Point 2)).ae_ne 0] with x hx
  rw [Real.norm_eq_abs]
  exact hf x (norm_pos_iff.mpr hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
