module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Turn

/-! The reference point and any exterior label transform with their exact product sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark (Book Interior Space moment Keeps)
open Mark.Orbit (polarity permute abs_polarity abs_sign turned_paint)
open Mobius.Table (Outside)
open Annulus (plain near)
open QFTInfra.Foundation (Point)
open MeasureTheory
open scoped Classical

namespace Color

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {L : Space J →ₗ[J] J}
    (b : Book κ) (g : Signed (Fin 2)) (c : Fin 2) (x : Outside)

def root := (wordAt b x,Frame.unit,c)

theorem root_interior : Interior (plain (root b c x)) := by
  refine ⟨Plain.join (Pattern.plain _ _ _) (fun _ => rfl),?_⟩
  have he : (fun i => ((plain (root b c x)).2 i).center) =
      Fin.append x.val.outer (fun _ : Fin 1 => (0 : Point 2)) := by
    funext i
    change Fin (x.val.length + 1) at i
    cases i using Fin.addCases <;>
      simp only [plain,root,wordAt,join,Pattern.at,Pattern.inverted,Fin.append_left,
        Fin.append_right,leaf,Frame.unit]
    · change (0 : Point 2) + (1:ℝ) • _ = _
      rw [one_smul,zero_add]
      rfl
    · rfl
  rw [he]
  exact Fin.append_injective_iff.mpr ⟨x.val.outer_distinct,fun _ _ _ => Subsingleton.elim _ _,
    fun i _ => Stress.Insertion.Radial.inv_ne (x.val.nonzero i)⟩

theorem root_polarity : polarity g (plain (root b c x)) =
    factor g x.val.label * g.sign c := by
  rw [plain,Letter.Period.Magnetic.Recovery.Full.polarity_join]
  exact congrArg (factor g x.val.label * ·) (Fin.prod_univ_one (fun _ => g.sign c))

theorem root_permute : permute g (plain (root b c x)) =
    plain (root b (g.perm c) (Eliminate.turned (1,g) x)) := by
  rw [plain,Letter.Period.Magnetic.Recovery.Full.permute_join,turned_paint]
  rfl

theorem root_moment (h : Keeps L g) :
    moment L (plain (root b c x)) =
      polarity g (plain (root b c x)) • moment L (permute g (plain (root b c x))) := by
  rw [root_polarity,root_permute,turned_paint,plain,plain,moment,moment,Mark.word_join,
    Mark.word_join,← h,map_mul]
  change L (Mark.sign J g (Mark.word J ((Pattern.inverted x).at b.unit Frame.unit)) *
    Mark.sign J g (Mark.word J (leaf (Frame.unit,c)))) = _
  rw [Mark.Orbit.sign_pattern,Mark.word_leaf,Mark.sign_token,smul_mul_assoc,
    mul_smul_comm,smul_smul,← map_mul,map_smul,IsScalarTower.algebraMap_smul J]
  dsimp only [root]
  rw [Mark.word_leaf]
  rfl

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
