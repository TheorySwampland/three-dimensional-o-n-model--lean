module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Restore

/-! A uniform comparison for replacing one complete cell suffices
for any grade and every prefix, including restricted neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

open Draw (Tape Task Cell)
open Trial (Joint)
open Trace (conditional)
variable {Ω E C : Type} {s p l : ℕ} [Fintype Ω] [Fintype Θ] [Fintype C] [Nonempty C]
    {W : Tape Ω Θ A B C E s m R} {J : Joint Ω Θ A B R' R} {c : ℝ}

/-- Bounded comparison of complete records agreeing off a cell. -/
def Comparable (W : Tape Ω Θ A B C E s m R) (Q : Law Ω) (c : ℝ) : Prop :=
  ∀ (i : Cell R) (y z : Ω), W.extra z = W.extra y →
    (∀ k, k ≠ i → W.cell k z = W.cell k y) → c * Q.mass y ≤ Q.mass z

theorem rate_lower (hw : W.Complete) (hc : Comparable W J.Q c)
    (p l : ℕ) (t : Θ) (e : Task s R) (x : Ω) :
    c / Fintype.card C ≤ W.rate J p l t e x := by
  choose z he hx hy using fun y => hw.patch y x e.2
  let u (y : Ω) := (W.cell e.2 y,z y)
  have hi : Function.Injective u := by
    intro y y' h
    have hz : z y = z y' := congrArg Prod.snd h
    refine hw.unique y y' ((he y).symm.trans ((congrArg W.extra hz).trans (he y'))) ?_
    intro k
    by_cases hk : k = e.2
    · subst k
      exact congrArg Prod.fst h
    exact (hy y k hk).symm.trans ((congrArg (W.cell k) hz).trans (hy y' k hk))
  exact fiber_price (f := W.key p l t e) (g := W.value e) x J.Q u hi
    (fun y h => restore h (hx y) (hy y)) (fun y => hc e.2 y (z y) (he y) (hy y))

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
