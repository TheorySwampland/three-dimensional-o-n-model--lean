module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Trail

/-! A cost for a family of tables closed under the six homogeneous insertions.
No symmetry between the two entries is assumed for the table being multiplied. This covers
also a scalar column read at a blank entry. See work/deficit.md, the pure signal correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {V : Type}

/-- The scalar multiplier shared by all pairs of slot types. -/
def scalar (c : ℝ) : Form V := fun _ _ => const c

/-- The correction evaluated coefficient by coefficient. -/
def residual (θ : ℝ) (D Γ X : Form V) : Form V := fun a b =>
  correction Table.Partition.Pure θ (D a b) (Γ a b) (X a b)

/-- The algebra of a fixed marked cost. It suffices to be insensitive to coefficients
beyond the observed degrees and to pay at most u for each of the low multipliers. -/
structure Price (P : Form V → ℝ → Prop) (D : Form V) (J : ℕ) (u : ℝ) : Prop where
  zero : P 0 0
  mono : ∀ {F c c'}, P F c → c ≤ c' → P F c'
  add : ∀ {F G c c'}, P F c → P G c' → P (F+G) (c+c')
  sub : ∀ {F G c c'}, P F c → P G c' → P (F-G) (c+c')
  scale : ∀ t : ℝ, ∀ {F c}, P F c → P (scalar t * F) (|t| * c)
  insert : ∀ (s : Bool) (d : ℕ), ∀ [NeZero d], d ≤ 3 → ∀ {F c}, Natural F → P F c →
    P (piece s d D * F) (u*c)
  congr : ∀ {F G c}, P F c → (∀ a b : Entry V, a.1 ≤ J → b.1 ≤ J → value F a b = value G a b) →
    P G c

theorem value_scalar (c : ℝ) (F : Form V) (a b : Entry V) :
    value (scalar c * F) a b = c * value F a b := const_mul_apply _ _ _

theorem natural_scalar (c : ℝ) : Natural (scalar c : Form V) := by
  intro a b r s i j
  exact pull_const _ _

theorem natural_zero : Natural (0 : Form V) := by
  intro a b r s i j
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
