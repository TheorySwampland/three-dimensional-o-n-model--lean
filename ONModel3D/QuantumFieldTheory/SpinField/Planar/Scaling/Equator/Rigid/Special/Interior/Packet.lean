module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Back

/-! Translating an overlapping magnetic packet in a fixed ball.
Only the endpoints of the motion need to miss the centre. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation MeasureTheory Filter Stress
open Stress.Insertion.Radial (Word Good vector)
open Stress.Insertion.Radial.Compressed (act inverseShift)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (packet)
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
  {a : Block} {w : Word} {u : Point 2}

include s

theorem packet_inner (ha : Shear.Net.Window.Interior a) (z : space Q Δ) :
    ⟪z,Shear.Net.Window.radial (normalizedKernel Q) Δ a⟫ =
      ∫ x, ⟪z,packet (normalizedKernel Q) Δ a x⟫ :=
  (scalar (Shear.Net.Window.packet_measurable s.geometry.conformal a)
    (Shear.Net.Window.packet_gram s.regular.products s.moments s.geometry.conformal ha ha).1 z).2

theorem packet_shift (hw : Good (inverseShift w u))
    (ha : Shear.Net.Window.Interior a)
    (hb : Shear.Net.Window.Interior (a.map (SchwartzMap.compSubConstCLM ℝ u))) :
    let G := magneticExtension (normalizedKernel Q)
    ⟪vector G Δ w,Shear.Net.Window.radial (normalizedKernel Q) Δ (a.map (SchwartzMap.compSubConstCLM ℝ u))⟫ =
      ⟪act G Δ w (1,u),Shear.Net.Window.radial (normalizedKernel Q) Δ a⟫ := by
  intro G
  rw [packet_inner s hb,packet_inner s ha]
  conv_lhs => rw [← integral_add_right_eq_self _ (fun _ : Fin (a.map (SchwartzMap.compSubConstCLM ℝ u)).n => u)]
  apply integral_congr_ae
  filter_upwards [ae_injective_config a.n] with x hx
  change Function.Injective x at hx
  let b := a.map (SchwartzMap.compSubConstCLM ℝ u)
  have hm : Shear.Net.Window.mass b.f (x + fun _ => u) = Shear.Net.Window.mass a.f x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change a.f i (x i + u - u) = _
    rw [add_sub_cancel_right]
  simp only [packet,real_inner_smul_right]
  erw [hm]
  by_cases hz : Shear.Net.Window.mass a.f x = 0
  · rw [hz,zero_mul,zero_mul]
  have hi : Function.Injective (fun i => x i + u) := fun _ _ he => hx (add_right_cancel he)
  exact congrArg (Shear.Net.Window.mass a.f x * ·)
    (word_pair s.geometry.conformal hw a.l (ha.good hx hz) (hb.good hi (hm.trans_ne hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
