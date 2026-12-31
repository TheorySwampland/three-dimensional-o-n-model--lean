module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Transition

/-! Transport the full reverse Taylor recursion. This
uses the source equality for every activated subset and
the single-insertion identity for every derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}
open Support (Carrier Fiber Space displace slide)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η θ : Wide} {B : ℝ} {k l m : ℕ} {X' Y' : Finset Site}
namespace Insertion

variable {e : Register.shift z X = Y} {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}

namespace Covariant

variable (h : Covariant e D E) (S : Source F u r θ V)
    {w : V} (hw : ∀ i j, S.column i w = S.column j w)
include h hw

theorem jet_slide (n l k m : ℕ) :
    (E.operation n).jet (S.seed Y l) k m (fun _ => w) =
      relay e ((D.operation n).jet (S.seed X l) k m (fun _ => w)) := by
  induction k generalizing m with
  | zero =>
    simp only [Operation.jet]
    split
    · exact S.seed_slide hw e l
    exact (map_zero _).symm
  | succ k ih =>
    rw [Operation.jet_successor,Operation.jet_successor,map_add,map_smul,map_sum,
      ih,relax_slide e D E]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [ih,h.insert_slide]

theorem series_slide (n : ℕ) (t : ℝ) :
    (E.recipe S).series n (fun _ => (t,w)) =
      displace e ((D.recipe S).series n (fun _ => (t,w))) := by
  rw [Recipe.series_eval,Recipe.series_eval,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul]
  refine congrArg (_ • ·) ?_
  change (E.recipe S).read n k ((E.operation n).jet (S.seed Y l) k (n-l-k) (fun _ => w)) =
    displace e ((D.recipe S).read n k ((D.operation n).jet (S.seed X l) k (n-l-k) (fun _ => w)))
  rw [h.jet_slide S hw,read_slide]

end Covariant
end Insertion


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
