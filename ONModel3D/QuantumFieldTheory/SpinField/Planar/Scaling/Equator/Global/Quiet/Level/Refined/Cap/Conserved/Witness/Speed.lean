module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compute the speed of the separation and of its radial power under the special conformal generator in the observation plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {m : Fin 2}
    {x : Config 2 2} {p : Point 2} {B : Tensor}
    {T : Family (Primary G Δ 3)} {Q : FieldLaw 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Matrix

theorem direction (hp : p ≠ 0) (u : Point 2) :
    fderiv ℝ radius p u = (u ⬝ᵥ p) / radius p := by
  have hu : u = ∑ i, u i • axis i := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  conv => lhs;rw [hu]
  rw [map_sum,dotProduct,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,radius_partial hp,mul_div_assoc]

def sum (x : Config 2 2) := x 0 0 + x 1 0

theorem speed_square (x : Config 2 2) :
    diff (special x 0) ⬝ᵥ diff x = sum x * radius (diff x)^2 := by
  simp only [diff,Stress.Insertion.Radial.special,sum,radius_sq,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,smul_eq_mul,axis,single_dotProduct,one_mul,dotProduct_comm (x 1) (x 0)]
  ring

theorem speed (hx : Good x) :
    fderiv ℝ radius (diff x) (diff (special x 0)) = sum x * radius (diff x) := by
  have hp := diff_ne hx
  rw [direction hp,speed_square]
  have hn := (radius_pos hp).ne'
  field_simp

def run (x : Config 2 2) (t : ℝ) := x + t • special x 0

theorem run_zero (x : Config 2 2) : run x 0 = x := by simp [run]

theorem run_flat (hp : flat x) (t : ℝ) : flat (run x t) := by
  intro i
  simp [run,Stress.Insertion.Radial.special,hp i,axis]

theorem power_speed (hx : Good x) (q : ℝ) :
    HasDerivAt (fun t => radius (diff (run x t)) ^ q)
      (q * sum x * radius (diff x) ^ q) 0 := by
  have hp := diff_ne hx
  have hh := through ((radius_smooth hp).differentiableAt (by simp)) (diff (special x 0))
  rw [speed hx] at hh
  have hr := radius_pos hp
  have hd := hh.rpow_const (p := q) (Or.inl (by simpa using hr.ne'))
  have he (t : ℝ) : diff (run x t) = diff x + t • diff (special x 0) := by
    simp only [diff,run,Pi.smul_apply,Pi.add_apply,smul_sub]
    abel
  simp only [zero_smul,add_zero] at hd
  simp_rw [he]
  refine hd.congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne']
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
