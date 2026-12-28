module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Anchor
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Conditional
import Mathlib.Tactic

/-! Decomposition of a conditional pair according to the endpoints of its paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Stiffness

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

theorem pair_mark (A : I → I → ℝ) (c : I → ℝ) (x : I → ℝ) (i j : I) :
    Wick.pair (ghost A c) (some i) (some j) (extend x) =
      x i * x j * Mark.signSum A c (fun s => ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ)) x := by
  rw [pair_spread, spread_eq A c (fun y => y i * y j), ← Mark.signSum_const_mul]
  congr 2
  funext s
  rw [Mark.signed_mem, Mark.signed_mem]
  ring

theorem pair_split (hs : ∀ i j, A i j = A j i) (x : I → ℝ) (i j : I) :
    Wick.kernel (ghost A c) (extend x) (some i) (some j) =
      Mark.kernel A c x i j + M A c x i j := by
  have hp (k) : first A c k = Wick.path A (Mark.fieldSource A c c) k := by
    rw [first_path hs, mass_mark]
    rfl
  change Wick.pair _ _ _ _ / mass A c x = _
  rw [pair_mark, Mark.pair_eq_path hs, Mark.kernel_eq_path, M, mass_mark, entry_path hs, hp,
    add_div]

variable [AddCommGroup T] [Fintype T] [DecidableEq T]

theorem expectation_split (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i j : T) :
    expectation (action β p h) (fun s => axis s i * axis s j) σ =
      Mark.kernel (interaction β p) (fun _ => h) (axis σ) i j + conduct β p h σ i j := by
  rw [expectation_pair, pair_split (interaction_symm β p)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
