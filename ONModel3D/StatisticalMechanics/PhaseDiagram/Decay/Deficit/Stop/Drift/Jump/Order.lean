module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Contract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Twin

/-! The input from a fixed group of terminal rows, including its tables after the deletion
of at most three slots. This is a pointwise bound at one observation. See onset/jump.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K J r d u : ℕ}

/-- The first-slot mark is on a removed slot. -/
def removed [NeZero d] (S : Pick d u) : Bool := decide (Pick.origin d u ∈ S.val)

/-- A comparison on the row weights for one choice of the removed slots. -/
def Subweight (site : Fin K → V) (m : ℕ) (v : ℝ) (j : Fin K) (I : Option (Set V))
    (χ : Cell J K V → ℝ) [NeZero d] (S : Pick d u) (hr : d+u ≤ J)
    (w : (Fin u → V) → ℝ) : Prop :=
  ∀ (x : Fin d → V) (y : Fin u → V),
    ∑ e : Fin (K+1) with j.val < e.val, χ ⟨⟨d+u,Nat.lt_succ_of_le hr⟩,(S.split.symm (x,y),e)⟩^2 ≤
      ((v^d)⁻¹)^2 * w y^2 *
        (if Marked (Lift.tag I (removed S)) x then alive site m x (j.val+1) else 0)

/-- Full and reduced diagonal bounds of the fixed row group. The reduced tables need
no common majorant and the weight is free to absorb the factorial. -/
structure Suborder (site : Fin K → V) (m : ℕ) (v : ℝ) (j : Fin K) (I : Option (Set V))
    (χ : Cell J K V → ℝ) (r : ℕ) (G : Entry V → Entry V → ℝ) (ρ z : ℝ) : Prop where
  order : 4 ≤ r
  last : r ≤ J
  support : ∀ a, χ a ≠ 0 → a.1.val = r
  full : √(norm (7/2) (lift Report.final χ Report.table j G)) ≤ ρ * z
  lower : ∀ d : ℕ, ∀ [NeZero d], d ≤ 3 → ∀ u (hu : d+u = r) (S : Pick d u),
    ∃ w : (Fin u → V) → ℝ, Subweight site m v j I χ S (hu.trans_le last) w ∧
      √(norm (7/2) (groupMatrix w (fun y => (⟨u,y⟩ : Entry V)) G)) ≤
        if removed S then ρ else ρ * z

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
