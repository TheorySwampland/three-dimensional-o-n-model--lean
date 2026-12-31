module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Total

/-! A translated initial family on a single diagonal suffices to transport
every jet on that diagonal. The supports keep their original total order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

open Acceleration.Start (Source)

namespace Bare.Covariant

variable {e : Register.shift z X = Y} {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Inputs V (N (Mark F u r X))} {Q : Inputs V (N (Mark F u r Y))}
    (h : Covariant e D E) (S : Source F u r θ V) {v : V}
    (hv : ∀ l m, Q l m (fun _ => v) = transmit e (P l m (fun _ => v)))

include h hv

theorem jet_slide (n l k m : ℕ) :
    jet (E.operation n) (Q l) k m (fun _ => v) =
      transmit e (jet (D.operation n) (P l) k m (fun _ => v)) := by
  induction k generalizing m with
  | zero => exact hv l m
  | succ k ih =>
    rw [next,next,map_add,map_smul,map_sum,ih,relax_slide e D E]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [ih,h.insert_slide]

theorem row_slide (n l : ℕ) :
    row (E.recipe S) Q n l (fun _ => v) =
      displace e (row (D.recipe S) P n l (fun _ => v)) := by
  rw [row_eval,row_eval,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  refine congrArg (_ • ·) ?_
  change (E.recipe S).read n k (jet (E.operation n) (Q l) k (n-l-k) (fun _ => v)) =
    displace e ((D.recipe S).read n k (jet (D.operation n) (P l) k (n-l-k) (fun _ => v)))
  rw [h.jet_slide hv,read_slide]

theorem coeff_slide (t : ℝ) (n : ℕ) :
    coeff (E.recipe S) Q (t,v) n = displace e (coeff (D.recipe S) P (t,v) n) := by
  simp only [coeff,series,Start.collect_eval,map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul,h.row_slide S hv]

end Bare.Covariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
