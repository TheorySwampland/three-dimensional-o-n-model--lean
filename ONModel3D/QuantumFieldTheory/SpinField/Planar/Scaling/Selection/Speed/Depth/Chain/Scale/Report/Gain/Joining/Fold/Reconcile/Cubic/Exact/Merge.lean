module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Factor

/-! A merged open state keeps the product of all transported signs. Concentric
packets use exactly the same two template weights at every marked sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Finset Network Diagram WordJet PowerSeries
open Diagram.Forest (roots children subtree)
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    {b : Book κ} {T : Matrix κ κ ℝ} {A B : ℝ}
    (p : Motion a x y) (g : ReadingAt s')

theorem merge_eq (b : Book κ) (D : Finset (Branch s)) (D' : Finset (Branch s'))
    (P : Branch s → Script s κ) (Q : Branch s' → Script s' κ) (f : Branch s → ℝ)
    (hd : ∀ i, i ∈ D ↔ p.vertex i ∈ D')
    (he : ∀ i ∈ D, carry p (value b (pull p g) (P i)) = C (f i) • value b g (Q (p.vertex i))) :
    carry p (value b (pull p g) (Cut.Scheme.merge D P)) =
      C (∏ i ∈ D, f i) • value b g (Cut.Scheme.merge D' Q) := by
  rw [merge,merge,map_prod,map_prod,prod_congr rfl he,Finset.prod_smul]
  exact congrArg ((∏ i ∈ D, C (f i)) • ·)
    (prod_bijective p.vertex p.vertex.bijective hd (fun _ _ => rfl))

theorem signed_leg (b : Book κ) (i : Leg s) :
    carry p (value b (pull p g) (Cut.Program.word {(b.scheme s).leg i})) =
      C (component a x (.inl i)) •
        value b g (Cut.Program.word {(b.scheme s').leg (p.leg i)}) := by
  rw [word,word]
  exact carry_token p (.inl i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
