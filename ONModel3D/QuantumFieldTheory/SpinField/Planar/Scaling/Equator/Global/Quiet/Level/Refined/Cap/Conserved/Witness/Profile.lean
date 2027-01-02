module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The radial two-leg coefficient of a degree-three primary depends on the displacement alone. Dilation and rotation reduce it to unit separation. -/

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


def word (m : Fin 2) (x : Config 2 2) : Space G Δ := state G Δ (fun _ => m) x

def profile (v : Space G Δ) (m : Fin 2) (x : Config 2 2) := ⟪v,word m x⟫

theorem position (hr : radius p • B.mulVec (axis 0) = p) :
    diameter p = radius p • (B.mulVec ∘ reference) := by
  have hh : radius p • B.mulVec ((1/2:ℝ) • axis 0) = (1/2:ℝ) • p := by
    rw [Matrix.mulVec_smul,smul_comm,hr]
  funext i
  fin_cases i
  · exact hh.symm
  change -((1/2:ℝ) • p) = radius p • B.mulVec (-((1/2:ℝ) • axis 0))
  rw [Matrix.mulVec_neg,smul_neg,hh]

include hc hb

theorem profile_scale (v : Primary G Δ 3) (m : Fin 2) (hx : Good x) (hr : UnitRadius r) :
    profile v.val m (r • x) = r^(3-2*Δ) * profile v.val m x := by
  have hh := flow_symm hc hb hr v.val (word (G := G) (Δ := Δ) m x)
  rw [word,(v.property.1 r hr),flow_state hc hb hr _ hx,real_inner_smul_left,
    real_inner_smul_right,energy_eq _ _ hr.1,Nat.cast_ofNat] at hh
  unfold profile word
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hr.1 (2*Δ)).ne'
  rw [← hh,← mul_assoc,← Real.rpow_add hr.1,show 2*Δ+(3-2*Δ) = 3 by ring]

theorem profile_reduce (v : Primary G Δ 3) (m : Fin 2) (hx : small x)
    (hB : B.transpose * B = 1) (he : radius (diff x) • B.mulVec (axis 0) = diff x) :
    profile v.val m x =
      radius (diff x)^(3-2*Δ) * profile (spatial G Δ B.transpose v.val) m reference := by
  have hg := diameter_good (diff_ne hx.1) hx.unit.2
  have he' : Good (fun i => x i + -center x) := by rwa [centered]
  have hm := Stress.Multiple.Expansion.Window.lowest_translate hc v.property.2
    (fun _ => m) hx.1 hx.2 hx.center he'
  rw [centered] at hm
  have hs : profile v.val m x = profile v.val m (diameter (diff x)) := hm
  rw [hs,position he,profile_scale hc hb v m (reference_good.spatial hB) hx.unit,
    profile,profile,word,word,← spatial_state hc hB _ reference_good,
    Thermal.Infrared.Energy.spatial_adjoint hc (Ward.Spin.transpose hB),
    Matrix.transpose_transpose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
