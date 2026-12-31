module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space

/-! The full cubic and internal symmetry acts on the magnetic word algebra. Its action commutes with radial steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group

open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Speed.Depth.Radial.Magnetic.Word

variable (J : Type) [CommRing J] [Algebra ℝ J] (g : Group3)

def letter (z : Leg) : Space J :=
  algebraMap ℝ J (g.2.sign z.2.2) • token J (point g.1 z.1,z.2.1,g.2.perm z.2.2)

def action : Space J →ₐ[J] Space J := substitute (letter J g)

theorem action_token (z : Leg) : action J g (token J z) = letter J g z := by
  rw [action,token,Cut.Free.token,substitute_single,one_smul,Multiset.map_singleton,
    Multiset.prod_singleton]

theorem action_single (w : Multiset Leg) (r : J) :
    action J g (AddMonoidAlgebra.single w r) = r • (w.map (letter J g)).prod :=
  substitute_single _ _ _

variable {J}

theorem action_move (a : Spacing) (x : Space J) :
    action J g (move J a x) = move J a (action J g x) := by
  refine token_ext (U := (action J g).comp (move J a))
    (V := (move J a).comp (action J g)) ?_ x
  intro z
  rw [AlgHom.comp_apply,AlgHom.comp_apply,move_token,action_token,action_token,letter,
    letter,map_smul,move_token]
  have he : point g.1 (a.val • z.1) = a.val • point g.1 z.1 :=
    (point_linear g.1).map_smul _ _
  simp only [resizeLeg,he]

theorem action_radial (B : Spacing) (x : Space J) (n : ℕ) :
    action J g ((radial J B^n) x) = (radial J B^n) (action J g x) := by
  rw [radial_move,radial_move,action_move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group
end
