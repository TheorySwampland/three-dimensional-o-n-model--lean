module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Input
public import ONModel3D.StatisticalMechanics.Translation

/-! A fixed cut leaves a collection of internal tests. If many vertices
touch the wall, one can retain a sparse set whose smaller cubes are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack

open ShortArm.Flag (Bond bonds arm)
open PhaseDiagram.Decay.Radial (rad)
open Cut (cube)

def localArm (n : ℕ) (x : Site) (A : Finset Bond) :=
  arm x (move x (Wire.wall n)) (A ∩ bonds (cube x n))

def Apart (n : ℕ) (X : Finset Site) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (cube x n) (cube y n)

open Classical in
def family (n t k : ℕ) :=
  ((box t).powersetCard k).filter (Apart n)

def trials (n : ℕ) (X : Finset Site) (A : Finset Bond) :=
  ∏ x ∈ X, localArm n x A

def big (n r k : ℕ) (A : Finset Bond) :=
  ∑ X ∈ family n (r-n) k, trials n X A

def bad (n r k : ℕ) (A : Finset Bond) : ℝ :=
  if (((box (2*n)).card * k : ℕ) : ℝ) < Cut.count r (r-n) A then 1 else 0

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack
end
