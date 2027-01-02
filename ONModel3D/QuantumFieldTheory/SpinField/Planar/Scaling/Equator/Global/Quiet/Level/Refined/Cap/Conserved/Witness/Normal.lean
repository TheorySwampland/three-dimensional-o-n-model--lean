module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! On the observation plane the double-normal stress component has a purely radial profile. The coefficient at unit separation determines all components there by the infinitesimal transverse rotation. -/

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


open Equator.Rigid.Special.Parity (rotate)
open Stress.Visible.Spin (Covariant)
variable (hT : SpinTwo G Δ (Stress.Insertion.Radial.Mirror.values T))

theorem normal_frame :
    B.transpose.mulVec (axis 2) = axis 2 → ∀ i, B.transpose i 2 = axis 2 i := by
  intro h i
  have he := congrFun h i
  simpa [axis] using he

include hT in
theorem normal_fixed (hB : B.transpose * B = 1) (h : B.mulVec (axis 2) = axis 2) :
    spatial G Δ B.transpose (T 2 2).val = (T 2 2).val := by
  have ht : B.transpose.mulVec (axis 2) = axis 2 := by
    exact (congrArg B.transpose.mulVec h).symm.trans (by rw [Matrix.mulVec_mulVec,hB,Matrix.one_mulVec])
  have hp (i) : B 2 i = axis 2 i := normal_frame ht i
  have he := hT.turn _ (Ward.Spin.transpose hB) 2 2
  simpa [Equator.Rigid.Special.Parity.rotate,hp,axis,Pi.single_apply,ite_smul,
    Stress.Insertion.Radial.Mirror.values] using he

include hc hb hT in
theorem normal (m : Fin 2) (hx : small x) (hp : flat x) :
    profile (T 2 2).val m x = radius (diff x)^(3-2*Δ) * profile (T 2 2).val m reference := by
  obtain ⟨B,hB,he,ht⟩ := turn_exists (diff_ne hx.1)
  rw [profile_reduce hc hb _ m hx hB he,
    normal_fixed hT hB (ht (by simp only [diff,Pi.sub_apply,hp 0,hp 1,sub_zero]))]

include hc hb in
theorem transverse (m : Fin 2) (v : Primary G Δ 3) :
    profile ((angles hc hb 3).Z v).val m reference = 0 := by
  have hz : Stress.Insertion.Radial.angular reference 1 2 = 0 := by
    funext i
    fin_cases i <;> simp [Stress.Insertion.Radial.angular,reference,diameter,axis]
  have hv := J_state hc hb (by decide : (1:Fin 3) ≠ 2) v (fun _ => m) reference_good
  rw [M,hz,map_zero,inner_zero_right] at hv
  exact hv

include hc hb in
theorem reference_zero (ht : Covariant (angles hc hb 3) T)
    (hz : profile (T 2 2).val m reference = 0) :
    ∀ i j, profile (T i j).val m reference = 0 := by
  have h (i j) := transverse hc hb m (T i j)
  have h₀ := h 0 2
  have h₁ := h 0 1
  have h₂ := h 1 1
  have h₃ := h 1 2
  have h₄ := congrArg (fun u : Primary G Δ 3 => profile u.val m reference) ht.traceless
  simp [ht.Z,Stress.Visible.Spin.action,ht.symmetric 2 1,profile,inner_add_left,
    Fin.sum_univ_three] at h₀ h₁ h₂ h₃ h₄
  unfold profile at hz
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ht.symmetric 1 0,ht.symmetric 2 0,ht.symmetric 2 1,profile] <;>
    linarith only [h₀,h₁,h₂,h₃,h₄,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
