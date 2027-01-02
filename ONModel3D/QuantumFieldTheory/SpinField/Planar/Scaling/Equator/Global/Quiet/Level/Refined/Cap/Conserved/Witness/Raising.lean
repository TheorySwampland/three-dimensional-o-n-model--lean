module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation
import Mathlib.Tactic.Ring

/-! Raise the planar normal stress component once. Its energy-four two-leg response is exactly the linear center coordinate times the original radial power. -/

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


open Stress.Insertion.Radial.Mirror (values)
open Thermal.Reheat.Axis.Scalar.Curl (raised_eigen)
variable (hT : SpinTwo G Δ (values T))
include hc hb hT

theorem normal_derivative (m : Fin 2) (hx : small x) (hp : flat x) :
    ⟪(T 2 2).val,fderiv ℝ (state G Δ (fun _ => m)) x (special x 0)⟫ =
      (3-2*Δ) * sum x * radius (diff x)^(3-2*Δ) * profile (T 2 2).val m reference := by
  have hd := (hasDerivAt_const (0:ℝ) (T 2 2).val).inner ℝ
    (through (state_deriv hc (fun _ => m) hx.1).differentiableAt (special x 0))
  rw [inner_zero_left,add_zero] at hd
  have ht : Tendsto (run x) (𝓝 0) (𝓝 x) := by
    have he : Continuous (run x) := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [run_zero] using he.tendsto (0:ℝ)
  refine hd.unique (((power_speed hx.1 (3-2*Δ)).mul_const
    (profile (T 2 2).val m reference)).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hx.eventually] with t ht
  exact normal hc hb hT m ht (run_flat hp t)

theorem special_read (m : Fin 2) (hx : small x) (hp : flat x) :
    ⟪(T 2 2).val,K G Δ (fun _ => m) x 0⟫ =
      3 * sum x * radius (diff x)^(3-2*Δ) * profile (T 2 2).val m reference := by
  have he : specialCoefficient Δ x 0 = 2*Δ * sum x := by
    rw [specialCoefficient,Fin.sum_univ_two,sum]
  have hn := normal hc hb hT m hx hp
  change ⟪(T 2 2).val,state G Δ (fun _ => m) x⟫ = _ at hn
  rw [K,inner_add_right,real_inner_smul_right,he,hn,normal_derivative hc hb hT m hx hp]
  ring

theorem raised (m : Fin 2) :
    ∃ u ∈ Band G Δ 4, ∀ x : Config 2 2, small x → flat x →
      profile u m x =
        3 * sum x * radius (diff x)^(3-2*Δ) * profile (T 2 2).val m reference := by
  obtain ⟨r,hr⟩ := exists_regular
  let v := Stress.Insertion.Radial.raised G Δ hr.radius 0 (T 2 2).val
  have hv : Eigen G Δ 4 v := by
    rw [show (4:ℝ) = 3+1 by norm_num]
    exact raised_eigen hc hb hr (T 2 2).property.1 0
  refine ⟨(r^(3:ℝ))⁻¹ • v,(Band G Δ 4).smul_mem _ hv.band,?_⟩
  intro x hx hp
  have he := raised_adjoint hc hb (transverse_bound hc hb) hr 0
    (raw (hx.1.word (fun _ => m))) (T 2 2).val
  rw [lift_raw,vector_eq_state,(T 2 2).property.1 r hr.radius,
    real_inner_smul_left,K₀,lin_raw] at he
  change ⟪v,state G Δ (fun _ => m) x⟫ = r^(3:ℝ) * ⟪_,K G Δ (fun _ => m) x 0⟫ at he
  rw [profile,word,real_inner_smul_left,he,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr.radius.1 _).ne',special_read hc hb hT m hx hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
