module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.InitialHistory

/-! Identical recorded readings after lowering the initial price, with no loss of the exact subset selected for observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel width_lower width_upper width_zero)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ χ : Wide} {B C : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η χ B X) (E : Record F W η θ C X)
    (hθ : θ.val ≤ χ.val) (hg : E.graph = D.graph)
    (hr : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → E.run a = D.run a)
set_option maxHeartbeats 800000
open Precision.Shuffle (advance splitAt)
variable (x y : ℕ → N W) (hd : D.closed)
    (hx : ∀ i, D.lower hθ (x i) = y i)
include hd hg hr hx

theorem lower_reverse (n : ℕ) :
    D.reverse x n = E.reverse y n := by
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,one_pow,one_smul]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [D.lower_exit E hθ hg hr x y hd hx (by omega : k ≤ n)]

theorem lower_activation (sites : W → Finset Site) (hs : Measurable sites)
    (Y : Finset Site) (n : ℕ) :
    D.activation x sites hs Y n = E.activation y sites hs Y n := by
  rw [activation,activation,D.lower_reverse E hθ hg hr x y hd hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
