module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Coefficient

/-! Extract the exact degree of a paid seed on a common subdivision. The zero parameter is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}
namespace Union

open Acceleration.Start (Source weightedRead)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Inputs coeff)
open Precision.Shuffle (coefficient program union splitAt)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u r : ℝ} (I : Bare F u r X η θ B) (J : Bare F u r Y η θ C)
    (S : Source F u r θ G)
    (P : Inputs G (N (Mark F u r X))) (Q : Inputs G (N (Mark F u r Y)))
    (t : ℝ) (v : G)

theorem actual (hi : I.Natural) {a : ℕ} (ha : a ≤ n) :
    Precision.Shuffle.coefficient t (endMap (marked I) (complete F u r X) n)
      (program (I.operation n) P (t • v)) a =
      t^a • coeff (I.recipe S) P (1,v) a := by
  have he : endMap (marked I) (complete F u r X) n = Precision.Shuffle.terminal (I.recipe S) n := by
    funext k
    rw [endMap,read I S]
    rfl
  rw [he,hi.coefficient I S P _ ha]
  have hv : (t,t • v) = t • ((1,v) : ℝ × G) :=
    Prod.ext (mul_one t).symm rfl
  rw [hv,coeff,coeff]
  change Precision.Seed.series (I.recipe S) P a
    (fun j => (fun _ : Fin a => t) j • ((1,v) : ℝ × G)) = _
  rw [ContinuousMultilinearMap.map_smul_univ,prod_const,card_univ,Fintype.card_fin]

def merged (n : ℕ) := Precision.Shuffle.union (combine (marked I) (marked J) n)
  (program (I.operation n) P (t • v)) (program (J.operation n) Q (t • v))

theorem merged_follows (hi : I.Natural) (hj : J.Natural) {l : ℕ} (hl : l ≤ n) :
    Precision.Shuffle.follows n (parallel (marked I) (marked J) n) (merged I J P Q t v n l) := by
  exact (compatible _ _ (marked_closed I hi) (marked_closed J hj) n).union_follows
    (fun i _ => Precision.Shuffle.program_follows _ _ _ i n)
    (fun j _ => Precision.Shuffle.program_follows _ _ _ j n) l hl

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
