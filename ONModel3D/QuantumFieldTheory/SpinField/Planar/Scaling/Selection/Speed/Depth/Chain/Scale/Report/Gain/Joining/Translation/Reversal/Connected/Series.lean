module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Jet

/-! Restore the price power of each initial assignment before summing interleavings. The final graph only needs the ordinary comparison on symmetric tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Support (Fiber)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (tokens tokens_operation)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ : Wide}
    {X : Finset Site} {g : Group3}
    {D E : Insertion F u r X η θ B} {n k l : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    {w : V} {x : ℕ → N (Token F u r X)} {t : ℝ}
set_option maxHeartbeats 500000

theorem Rotates.weighted_series (ho : Rotates g D E)
    (he : X.image (site g.1) = X) (hd : (tokens D).closed)
    (hw : ∀ l, Related θ g (t^l • x l) (S.seed X l (fun _ => w)))
    (n : ℕ) :
    Paired η g (select F u r X (t^n • (tokens D).reverse x n))
      ((E.recipe S).series n (fun _ => (t,w))) := by
  rw [← (tokens D).recovered x t hd (le_refl n),Recipe.series_eval]
  simp only [Precision.Shuffle.coefficient,Precision.Shuffle.final,Precision.Shuffle.splitAt,
    Precision.Shuffle.evaluate,map_sum,map_smul]
  refine paired_sum fun l _ => Paired.smul (paired_sum fun k hk => Paired.smul ?_ _) _
  have hh := ho.input S (hw l) (n := n) (k := k) (by have := mem_range.mp hk; omega) (n-l-k)
  rw [exit_select D]
  exact paired_drop (width_lower ..) (related_select he hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
