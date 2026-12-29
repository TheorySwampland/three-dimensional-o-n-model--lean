module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial

/-! # Orthogonal motions of magnetic packets

Pairing against the adjoint reduces covariance to scalar integrals.
The same orthogonal matrix acts on every slot of the word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation MeasureTheory Filter Stress
open Stress.Insertion.Radial (spatial_state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (packet)
open Selection.Letter.Packet.Field.Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem packet_turn (s : System Q Δ) {B : Tensor} (hB : B.transpose * B = 1)
    {a : Block} (ha : Shear.Net.Window.Interior a) :
    let G := magneticExtension (normalizedKernel Q)
    Stress.Insertion.Radial.spatial G Δ B (Shear.Net.Window.radial (normalizedKernel Q) Δ a) =
      Shear.Net.Window.radial (normalizedKernel Q) Δ (a.map (twist hB)) := by
  intro G
  apply ext_inner_left ℝ
  intro z
  rw [← ContinuousLinearMap.adjoint_inner_left]
  erw [packet_inner s ha,packet_inner s (twist_interior hB ha)]
  conv_rhs => rw [← positions hB]
  apply integral_congr_ae
  filter_upwards [ae_injective_config a.n] with x hx
  change Function.Injective x at hx
  have hm : Shear.Net.Window.mass (a.map (twist hB)).f (B.mulVec ∘ x) =
      Shear.Net.Window.mass a.f x :=
    Finset.prod_congr rfl fun i _ => twist_image hB (a.f i) (x i)
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [packet,map_smul,real_inner_smul_right]
  erw [hm]
  by_cases hz : Shear.Net.Window.mass a.f x = 0
  · rw [hz,zero_mul,zero_mul]
  exact congrArg (Shear.Net.Window.mass a.f x * ·)
    (congrArg (inner ℝ z) (spatial_state s.geometry.conformal hB a.l (ha.good hx hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
