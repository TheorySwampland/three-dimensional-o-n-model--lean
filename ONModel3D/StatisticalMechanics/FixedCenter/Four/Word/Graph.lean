module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Single

/-! The two angular layers at one observation time, oneaxis/branch.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram Four.Stream

variable {N : ℕ+} {V E : Type}

abbrev Link (E : Type) := Bool × Leaf.Bond E

def graph (G : Graph N V E) (e : Link E) : XY.Charge (Table V E) :=
  XY.evaluation (e.1, Leaf.src G.u G.v e.2) / XY.evaluation (e.1, Leaf.dst V e.2)

def rates (G : Graph N V E) (s : ℝ) (p : Profile N V E) (e : Link E) : ℝ :=
  G.branchRate s p e.1 e.2

def anchor (i : V) (k : ℕ) : XY.Charge (Table V E) :=
  (XY.evaluation (true, Sum.inl i) / XY.evaluation (false, Sum.inl i)) ^ k

def amplitude (G : Graph N V E) (p : Profile N V E) (i : V) (k : ℕ) : ℝ :=
  (‖G.A p.1.1 i true‖ * ‖G.A p.1.1 i false‖) ^ k

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
