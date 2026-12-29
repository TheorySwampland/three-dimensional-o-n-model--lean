module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge

/-! # Translation on concentric supports

The field law supplies a genuine action on equivalence classes.
The radius estimate lifts the action to the two nested balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace regionSpace_mono raw_mem)

open Selection.Letter.Packet.Field.Annulus (move_preserving move_zero move_add)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)

theorem shift_zero (F : Ambient Q) : shift s 0 F = F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving F (move_preserving s.normalized 0)] with ω hω
  exact hω.trans (congrArg (⇑F) (move_zero ω))

theorem shift_add (x y : Point 2) (F : Ambient Q) :
    shift s x (shift s y F) = shift s (x+y) F := by
  have hx := move_preserving s.normalized x
  have hy := move_preserving s.normalized y
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (shift s y F) hx,
    hx.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving F hy),
    Lp.coeFn_compMeasurePreserving F (move_preserving s.normalized (x+y))] with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  exact congrArg (⇑F) ((move_add y x ω).trans (congrArg (fun u =>
    Selection.Letter.Packet.Field.Annulus.move u ω) (add_comm y x)))

theorem shift_ball {x : Point 2} {r R : Spacing} {F : Ambient Q}
    (h : r.val + Critical.Interaction.radius x ≤ R.val) (hF : F ∈ interior Q 0 r) :
    shift s x F ∈ interior Q 0 R := by
  apply (region_ball s R).mpr
  refine regionSpace_mono s.regular.products ?_
    (shift_region s x ((region_ball s r).mp hF))
  intro y hy
  have he : Critical.Interaction.radius (y-x) < r.val := hy
  exact (Insertion.Wick.radius_comp y x).trans_lt
    ((add_lt_add_left he _).trans_le h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
