module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Result
import Mathlib.Tactic

/-! The scalar path cutoff, its boundary allowance and independent coordinate
resampling on a finite mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

abbrev Column (m : ℕ) := Sample m Unit

variable {ι : Type} {m : ℕ}

def χ (K : ℝ) (W : Sample m ι) (i : ι) :=
  min 1 (max 0 (2 - 2 * maximum W i / K))

def κ (m : ℕ) (Δ K : ℝ) := ∫ W, χ K W () ∂law m Unit Δ

def F (K : ℝ) (W : Sample m ι) (i : ι) : ℝ :=
  if K/4 ≤ maximum W i then 2/K else 0

def weight (K : ℝ) (S : Finset ι) (W : Sample m ι) :=
  ∏ i ∈ S, χ K W i

def normalized (Δ K : ℝ) (S : Finset ι) (W : Sample m ι) :=
  weight K S W / κ m Δ K ^ S.card

def column (W : Sample m ι) (i : ι) : Column m := fun j _ => W j i

def splice [DecidableEq ι] (W : Sample m ι) (i : ι) (w : Column m) : Sample m ι :=
  fun j => Function.update (W j) i (w j ())

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
