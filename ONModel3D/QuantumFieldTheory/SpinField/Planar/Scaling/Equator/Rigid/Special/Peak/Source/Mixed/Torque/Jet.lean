module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Jet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The first-order coefficient of the translated temporal special
field is twice the spatial rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor)
open Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)
open Source.Flux.Pole (region)
open Radial.Cylinder (Flat integrable_density charge_sub)
open Radial.Forecast.Experiment (enlarge_bound)
open scoped Topology ContDiff

variable {T U S : Point 2 → Tensor} {V : Point 2 → Point 2} {D h : ℝ} {a : Point 2}

local notation "K" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
local notation "P" => fun _ : Point 2 => -(QFTInfra.CFT.axis 2 : Point 2)

theorem polynomial (i : Fin 3) (hi : i ≠ 2) (h : ℝ) :
    (fun x : Point 2 => K (x+h • QFTInfra.CFT.axis i)) =
      K + (2*h) • Probe.angular 2 i + h^2 • (P) := by
  have he : K (h • QFTInfra.CFT.axis i) = h^2 • -(QFTInfra.CFT.axis 2 : Point 2) := by
    funext k
    have hr : QFTInfra.Foundation.radius (h • QFTInfra.CFT.axis i : Point 2)^2 = h^2 := by
      rw [QFTInfra.Foundation.radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [QFTInfra.CFT.axis,Pi.single_apply]
    simp only [Thermal.Exclusion.Delete.Exterior.Shell.velocity,inv_one,Stress.WardFlux.specialField,hr,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,Pi.neg_apply,show QFTInfra.CFT.axis i 2 = (0:ℝ) from Pi.single_eq_of_ne hi.symm _]
    ring
  rw [Probe.expand_jet,he]
  funext x k
  fin_cases i
  · simp [QFTInfra.CFT.axis]
    ring
  · simp [QFTInfra.CFT.axis]
    ring
  · exact (hi rfl).elim

theorem Balanced.integrable (ht : Balanced T D) (hd : 0 < D) (hv : Continuous V) :
    Integrable (density T V (enlarge D)) :=
  integrable_density hv (enlarge_smooth _) (enlarge_compact hd)
    fun x hx => ht.continuous x (within_band hd (slope hd hx))

theorem jet (ht : Balanced T D) (hd : 0 < D) (i : Fin 3) (hi : i ≠ 2)
    (hh : ‖(h • QFTInfra.CFT.axis i : Point 2)‖ < D/4) :
    charge (fun x => T (x-h • QFTInfra.CFT.axis i)) K (enlarge D) =
      charge T K (enlarge D) + (2*h) * charge T (Probe.angular 2 i) (enlarge D) +
        h^2 * charge T (P) (enlarge D) := by
  rw [move ht hd hh (velocity_smooth _) (killing _),polynomial i hi h]
  have he : density T (K + (2*h) • Probe.angular 2 i + h^2 • (P)) (enlarge D) =
      fun x => density T K (enlarge D) x + 2*h * density T (Probe.angular 2 i) (enlarge D) x +
        h^2 * density T (P) (enlarge D) x := by
    funext x
    simp only [density,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hk := ht.integrable hd (velocity_smooth 1).continuous
  have hi' := (ht.integrable hd (Probe.angular_continuous 2 i)).const_mul (2*h)
  have hp := (ht.integrable hd (V := (P)) continuous_const).const_mul (h^2)
  have hsum : Integrable (fun x => density T K (enlarge D) x +
      2*h * density T (Probe.angular 2 i) (enlarge D) x) := hk.add hi'
  unfold charge
  rw [he,integral_add hsum hp,integral_add hk hi',integral_const_mul,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
