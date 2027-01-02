module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Association
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Step

/-! Cancel the middle matrix between the static and displaced inverse equations. Association and cancellation take place on entire weighted arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Meet Selection.Path Selection.Path.Series
open Period (Parallel Stacked exact_diagonal)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {P Q : Family ℕ X (G →L[ℝ] G)}
    {D H : ℕ → Family ℕ X (G →L[ℝ] G)}

local notation "I₀" => Series.identity ℕ X G

theorem cancel (hw : PositiveScale l w)
    (hh : Parallel l w v D (fun _ => P)) (hH : Stacked l H) (hQ : BoundedCoeff l Q)
    (hd : ∀ᶠ s in l, ∀ i n x, (D i ⋄ H i) s n (fun _ => x) = I₀ s n (fun _ => x))
    (hp : IsIdentity l (Q ⋄ P)) : Parallel l w v H (fun _ => Q) := by
  have hi : Stacked l (fun _ => I₀) := Stacked.constant bounded_identity
  have hq := Stacked.constant hQ
  have h₁ : Parallel l w v (fun i => D i ⋄ H i) (fun _ => I₀) :=
    Parallel.local hw (hh.left.chain hH) hi (fun _ _ => hd.mono fun _ hs i _ x => hs i _ x)
  have h₂ : Parallel l w v (fun _ => Q ⋄ P) (fun _ => I₀) :=
    Parallel.local hw (hq.chain hh.right) hi (fun _ _ => hp.mono fun _ hs _ _ x => hs _ x)
  have h₃ := ((hh.symm.chain hH.refl).trans h₁)
  have h₄ := (h₂.chain hH.refl).symm.trans (Parallel.assoc hw hq hh.right hH)
  have hl : Parallel l w v H (fun i => I₀ ⋄ H i) :=
    Parallel.local hw hH (hi.chain hH) fun n _ => .of_forall fun s i _ x =>
      (exact_diagonal (identity_ok.after (H i)) s n x).symm
  have hr : Parallel l w v (fun _ => Q ⋄ I₀) (fun _ => Q) :=
    Parallel.local hw (hq.chain hi) hq fun n _ => .of_forall fun s _ _ x =>
      exact_diagonal (identity_ok.before Q) s n x
  exact hl.trans (h₄.trans ((hq.refl.chain h₃).trans hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
