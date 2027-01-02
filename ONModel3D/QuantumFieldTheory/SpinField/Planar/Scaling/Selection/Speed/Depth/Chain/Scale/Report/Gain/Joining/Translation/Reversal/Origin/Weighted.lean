module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.DiagonalProduct

/-! The two sides of each Cauchy product have a single real time. Symmetric tests see its value through limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

variable (h : RoomFor r u v w X Y Z) (η : Wide)
    {p : ℕ → Space F u r X} {q : ℕ → Space F v r Y} {s : ℕ → Space F w r Z}
    {α : Space F u r X} {β : Space F v r Y} {γ : Space F w r Z}

theorem weighted_product (t : ℝ) (n : ℕ) :
    t^n • (∑ i ∈ range (n+1), h.glue η (p i) (q (n-i))) =
      ∑ i ∈ range (n+1), h.glue η (t^i • p i) (t^(n-i) • q (n-i)) := by
  rw [smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [RoomFor.glue,map_smul,_root_.smul_apply,smul_smul,
    mul_comm (t^(n-i)),← pow_add,he]

theorem same_product (t : ℝ)
    (hp : Summable fun i => ‖t^i • p i‖) (hq : Summable fun i => ‖t^i • q i‖)
    (hs : Summable fun i => ‖t^i • s i‖)
    (he : ∀ n, Same η (s n) (∑ i ∈ range (n+1), h.glue η (p i) (q (n-i)))) :
    Same η (∑' n, t^n • s n) (h.glue η (∑' i, t^i • p i) (∑' j, t^j • q j)) := by
  refine Same.limit hs.of_norm.hasSum
    (history_convolution h η hp.of_norm.hasSum hq.of_norm.hasSum hp hq) ?_
  intro n
  rw [← weighted_product h η t n]
  exact (he n).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
