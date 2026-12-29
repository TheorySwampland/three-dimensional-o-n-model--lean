module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Place
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge

/-! A translation inside a larger sphere can be moved to
a reflected word. In the magnetic space, remove both possible
centres of inversion before passing to the closure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation MeasureTheory Filter Stress
open Selection.Letter.Packet.Field.Radial
open Stress.Insertion.Radial (Word Good vector)
open Stress.Insertion.Radial.Compressed (act inverseShift)
open Stress.Shear.Net.Window (Atom raw)
open Current.Lattice.Unique (Within regionSpace)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (R : Spacing)
  {r : Spacing} {u : Point 2} {w : Word}

theorem translate (hr : r.val ≤ R.val)
    (hu : r.val + Critical.Interaction.radius u ≤ R.val)
    (hw : Good (inverseShift w (R.val⁻¹ • u))) (X : interior Q 0 r) :
    let G := magneticExtension (normalizedKernel Q)
    ⟪vector G Δ w,read s R (shift s u X)⟫ =
      ⟪act G Δ w (1,R.val⁻¹ • u),read s R X⟫ := by
  intro G
  let U := {y | Critical.Interaction.radius y < r.val}
  have hx : X.val ∈ regionSpace s.regular.products ((U \ {0}) \ {-u}) := by
    rw [← excise s,← excise s]
    exact (region_ball s r).mp X.property
  let L := (innerSL ℝ (vector G Δ w)).comp
    ((read s R).comp (shift s u).toContinuousLinearMap)
  let T := (innerSL ℝ (act G Δ w (1,R.val⁻¹ • u))).comp (read s R)
  refine region_linear s L T ?_ hx
  intro a ha
  have hb₀ : Within (({y | Critical.Interaction.radius y < R.val} \ {0}) \ {-u}) a :=
    ha.mono fun _ hy => ⟨⟨lt_of_lt_of_le hy.1.1 hr,hy.1.2⟩,hy.2⟩
  obtain ⟨b,hb,_,rfl⟩ := unplace Δ R u hb₀
  have hc : Within ({y | Critical.Interaction.radius (y + u) < R.val} \ {-u})
      (b.place Δ R 0) := by
    refine ha.mono fun y hy => ⟨?_,hy.2⟩
    have hh := Insertion.Wick.radius_comp (y+u) u
    rw [add_sub_cancel_right] at hh
    exact lt_of_le_of_lt hh ((add_lt_add_left hy.1.1 _).trans_le hu)
  have hd := push_interior Δ R u hc
  let v := R.val⁻¹ • u
  let d := b.map (SchwartzMap.compSubConstCLM ℝ v)
  change ⟪vector G Δ w,read s R (shift s u (raw s.regular.products (b.place Δ R 0)))⟫ =
    ⟪act G Δ w (1,v),read s R (raw s.regular.products (b.place Δ R 0))⟫
  rw [shift_raw,push,read_atom s R (⟨d,hd⟩ : Atom),read_atom s R (⟨b,hb⟩ : Atom)]
  exact packet_shift s hw hb hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
