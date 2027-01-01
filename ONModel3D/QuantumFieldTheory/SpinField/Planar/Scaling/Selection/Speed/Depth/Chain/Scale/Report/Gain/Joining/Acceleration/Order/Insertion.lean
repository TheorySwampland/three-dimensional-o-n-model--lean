module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Column

/-! Repeated local insertions do not enlarge the support of
the source data read by one initial coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow

open Support (Space)
open Start
open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {θ : Wide} {B : ℝ} (S : Source F u r θ V) {v w : V}
    (hs : ∀ x ∈ X, S.column x v = S.column x w)
include hs


variable (R : Insertion F u r X η θ B)

theorem jet_eq (n l k m : ℕ) :
    (R.operation n).jet (S.seed X l) k m (fun _ => v) =
      (R.operation n).jet (S.seed X l) k m (fun _ => w) := by
  induction k generalizing m with
  | zero =>
    simp only [Operation.jet]
    split
    · exact seed_eq S hs l
    rfl
  | succ k ih =>
    rw [Operation.jet_successor,Operation.jet_successor,ih]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    rw [ih]

theorem initial_eq (n : ℕ) (t : ℝ) :
    (R.recipe S).series n (fun _ => (t,v)) = (R.recipe S).series n (fun _ => (t,w)) := by
  rw [Recipe.series_eval,Recipe.series_eval]
  refine sum_congr rfl fun l _ => congrArg (_ • ·) (sum_congr rfl fun k _ => ?_)
  refine congrArg (_ • ·) (congrArg ((R.recipe S).read n k) ?_)
  exact jet_eq S hs R n l k (n-l-k)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
