module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Series
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Passage

/-! For inversion centers in the time-zero plane, the reflection in
the double-inversion formula fixes the time axis. No invariance under
a rotation mixing time and space is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion axis)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Stress.Multiple.Expansion.Window (Block kelvin)
open Stress.Shear.Net.Window renaming raw → monomial
open Current.Lattice.Unique (Within)
open Stress.Geometry (reflection_orthogonal reflection_apply)
open UniqueCFT.Kelvin (Good)
open scoped RealInnerProductSpace Matrix

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {x : Point 2}
    (T : Component Q Δ)
local notation "sys" => T.system
local notation "insertAt" => Vertex.insertion T.system T.joint T.vector

theorem invert_word (hx : x ≠ 0) (ht : x 0 = 0) {a : Block} (hg : a.good)
    (ha : Within (remote x R) a)
    (hb : Within (remote (inversion x) r) (Vertex.image Δ 0 a)) :
    ⟪insertAt (inversion x) r,monomial T.system.regular.products (Vertex.image Δ 0 a)⟫ =
      radius x^6 * ⟪insertAt x R,monomial T.system.regular.products a⟫ := by
  have hh : (Stress.reflection x).mulVec (axis 0) = axis 0 := by
    simp only [reflection_apply,axis,dotProduct_single,ht,zero_mul,mul_zero,zero_smul,sub_zero]
  have he := Vertex.double_image_at (Δ := Δ) hx hg ha hb
  have hw := Vertex.image_within (Δ := Δ) hb
  have hg' := Vertex.image_good_remote (Δ := Δ) hb
  have hu := Vertex.twist_window (reflection_orthogonal hx) hw hg'
  rw [he,Vertex.reflection_twice _ hx] at hu
  rw [Vertex.inversion_pair sys T.joint T.vector hb,he,Vertex.response_twist sys T.joint
    (reflection_orthogonal hx) (T.fixed _ (reflection_orthogonal hx) hh) hu.1 hu.2]
  exact Vertex.zoom_at sys T.joint T.eigen T.lowest hx ha (Vertex.word_inside sys hu.1)

theorem invert_packet (hx : x ≠ 0) (ht : x 0 = 0) {f : RealTest} (hg : Good f)
    (ha : tsupport ⇑f ⊆ remote x R)
    (hb : tsupport ⇑(kelvin Δ f) ⊆ remote (inversion x) r) (c : ℝ) :
    ⟪insertAt (inversion x) r,packet sys c (kelvin Δ f)
      ((Stress.Multiple.Expansion.Window.kelvin_acts Δ).good hg).1⟫ =
      radius x^6 * ⟪insertAt x R,packet sys c f hg.1⟫ := by
  have hk := ((Stress.Multiple.Expansion.Window.kelvin_acts Δ).good hg).1
  have h₁ := expansion sys (insertAt (inversion x) r) c (kelvin Δ f) hk
  have h₂ := (expansion sys (insertAt x R) c f hg.1).mul_left (radius x^6)
  refine h₁.unique (h₂.congr_fun fun n => ?_)
  have he : Vertex.image Δ 0 (copies f n) = copies (kelvin Δ f) n := by
    rw [Vertex.image_zero_eq]
    rfl
  have hh : Within (remote (inversion x) r) (Vertex.image Δ 0 (copies f n)) := by
    rw [he]
    exact fun _ => ⟨hk,hb⟩
  have hi := invert_word T hx ht (a := copies f n) (fun _ => hg)
    (R := R) (fun _ => ⟨hg.1,ha⟩) hh
  rw [he] at hi
  rw [hi,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
