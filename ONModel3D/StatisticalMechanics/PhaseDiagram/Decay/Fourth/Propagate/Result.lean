module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Outer

/-! The support laws of a homogeneous limit follow from the vanishing for a Laplacian which
is separated by a plane and from the bound for adjacent windows: summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

variable {S : Form}

/-- The two Laplacians of the pair near the origin only meet at one point. -/
theorem local_of_lone (hS : Homogeneous S) (hl : Lone S) : Local S :=
  local_of_positive hS.toPositive hl

/-- The two Laplacians of different pairs at the origin and off the origin do not interact. -/
theorem outer_of_near (hS : Homogeneous S) (hl : Lone S) (hn : Near S) : Outer S :=
  outer_of_positive hS.toPositive hl hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
