module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Result
import Mathlib.Tactic

/-! Single-coordinate translations of the forward or reverse Gaussian
innovation, and their two-sided upper bound on a nonnegative weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

variable {ι : Type} [DecidableEq ι] {m : ℕ}

def direction (rev : Bool) (j : Fin m) (i : ι) : Sample m ι :=
  fun l k => if k = i then (if rev then bridge j l else impulse j l) else 0

def node (rev : Bool) (j : Fin m) : ℕ :=
  if rev then j.val+1 else j.val

def shift (rev : Bool) (j : Fin m) (i : ι) (r : ℝ) (W : Sample m ι) :=
  W + r • direction rev j i

def Control (rev : Bool) (j : Fin m) (i : ι) (L : ℝ) (D F : Sample m ι → ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝 0, ∀ W, D (shift rev j i r W) ≤ Real.exp (L*|r|) * D W + |r| * F W

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
