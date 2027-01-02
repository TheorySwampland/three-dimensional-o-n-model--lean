module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Gate

/-! Filtering commutes with the rigid action at the level of the actual ordered family. This keeps the enumeration used for the next gate rather than imposing a new order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}

theorem map_each {f : Flow.Sphere → Item → Item}
    (h : ∀ i, f (R.sphere q) (R.item i) = R.item (f q i)) (w : Flow.Family) :
    each f (R.sphere q) (R.family w) = R.family (each f q w) :=
  Sigma.ext rfl (heq_of_eq (funext fun i => h (w.2 i)))

theorem map_sift {S : Set (Flow.Sphere × Item)}
    (h : ∀ i, (R.sphere q,R.item i) ∈ S ↔ (q,i) ∈ S) (w : Flow.Family) :
    sift S (R.sphere q) (R.family w) = R.family (sift S q w) := by
  let selected (s : Finset (Fin w.1)) : Flow.Family :=
    ⟨s.card,fun i => R.item (w.2 (s.orderEmbOfFin rfl i))⟩
  exact congrArg selected (show (univ.filter fun i => (R.sphere q,R.item (w.2 i)) ∈ S) =
    (univ.filter fun i => (q,w.2 i) ∈ S) from filter_congr fun i _ => h (w.2 i))

theorem low (q : Flow.Sphere) (i : Item) :
    (R.sphere q,R.item i) ∈ lowSet ↔ (q,i) ∈ lowSet := by
  simp only [lowSet,Set.mem_ofPred_eq,sphere,R.center,R.first,R.gap]

theorem high (B : ℝ) (q : Flow.Sphere) (i : Item) :
    (R.sphere q,R.item i) ∈ highSet B ↔ (q,i) ∈ highSet B := by
  simp only [highSet,Set.mem_ofPred_eq,sphere,R.center,R.last,R.gap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
