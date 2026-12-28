module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Plane

/-! # Change only the charged label to the radial frame -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T : Module.End ℝ W} {A : Action W} {x : W} {d : ℝ}

def frame (F : Section W H) (hn : Shift.Nil T) : Section W H :=
  ⟨F.val.comp (Shift.exp hn),fun x z => F.property (Shift.exp hn x) z⟩

theorem frame_eq (F : Section W H) (hn : Shift.Nil T) (x : W) (z : Point 2) :
    (frame F hn).val x z = F.val (Shift.exp hn x) z := rfl

theorem frame_primary (F : Section W H) (hn : Shift.Nil (A.K 2)) (hx : A.Primary d x) :
    (frame F hn).val x = F.val x := congrArg F.val (Shift.exp_fixed hn (hx.kill 2))

theorem frame_lower (F : Section W H) (hn : Shift.Nil (A.K 2))
    (ha : A.Law) (i : Fin 3) (x : W) :
    (frame F hn).val (A.K i x) = F.val (A.K i (Shift.exp hn x)) :=
  congrArg F.val (ha.lower_commutes hn i x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
