module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Profile
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Result
import Mathlib.Tactic

/-! The local change of radial variables in oneaxis/branch.md, (6).
The selected edges contain all edges touching a modified original site.
Every selected edge is changed in both layers and at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

/-- The selected edges contain all interactions involving a modified spin. -/
def Covers (G : Graph N V E) (X : Finset V) (Y : Finset E) : Prop :=
  ∀ e, G.u e ∈ X ∨ G.v e ∈ X → e ∈ Y

/-- A local cutoff for the original record. -/
def Good (s L : ℝ) (Y : Finset E) (p : Profile N V E) : Prop :=
  (∀ e ∈ Y, ∀ l : Bool, p.1.2 (e,l) ≤ L) ∧
    ∀ e ∈ Y, ∀ o l : Bool, |p.2 ((e,o),l) - 1| ≤ Real.sqrt s * L

/-- The strand bonds on which we require a positive gap between the rates. -/
def Active (G : Graph N V E) (X : Finset V) (Y : Finset E) (a : Leaf.Bond E) : Prop :=
  a.1.1 ∈ Y ∧ (a.2 = true → Leaf.corner G.u G.v a.1 ∈ X)

def leaves {I : Type} [DecidableEq I] (δ ε : ℝ) (S : Finset I) (x : I → ℝ) (i : I) :=
  if i ∈ S then leaf δ ε (x i) else x i

def shift (L : ℝ) (Y : Finset E) (x : Center E → ℝ) (j : Center E) :=
  x j + if j.1 ∈ Y then L⁻¹ else 0

def change (G : Graph N V E) (s L : ℝ) (X : Finset V) (Y : Finset E) (p : Profile N V E) :
    Profile N V E :=
  ((Raise.patch G.axes (L⁻¹ ^ 6) X p.1.1, shift L Y p.1.2),
    leaves (s / L) L⁻¹ ((Y ×ˢ univ) ×ˢ univ) p.2)

def cost (β : ℝ) : ℝ := 10 * β + 4 / β + 64

theorem origin (G : Graph N V E) (s L : ℝ) (X : Finset V) (Y : Finset E) (p : Profile N V E) :
    (change G s L X Y p).1.1 = Raise.patch G.axes (L⁻¹ ^ 6) X p.1.1 := rfl

theorem center (G : Graph N V E) (s L : ℝ) (X : Finset V) (Y : Finset E) (p : Profile N V E)
    (j : Center E) :
    (change G s L X Y p).1.2 j = p.1.2 j + if j.1 ∈ Y then L⁻¹ else 0 := rfl

theorem tip (G : Graph N V E) (s L : ℝ) (X : Finset V) (Y : Finset E) (p : Profile N V E)
    (i : Branch E) :
    (change G s L X Y p).2 i =
      if i.1.1 ∈ Y then leaf (s / L) L⁻¹ (p.2 i) else p.2 i := by
  simp [change, leaves]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
