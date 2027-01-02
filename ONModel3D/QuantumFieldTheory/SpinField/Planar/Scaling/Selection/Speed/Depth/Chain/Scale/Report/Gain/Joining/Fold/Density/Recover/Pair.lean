module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Signed

/-! Read every insertion on the union of its support and the cylinder. Transport this union into a single physical panel and sum there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual Actual.Ancestor
open PowerSeries (coeff)
open WordJet (Direction)
open Meet.Reading (project positive)
open Recovery.Letter (Word)
open Actual.Jet (Laws)
open Actual.Ancestor.Advance (panel_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ} {n H N j k : ℕ} {E : Finset Site}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)
local notation "read" => panel_read hκ hq F s x i
local notation "C₀" => PowerSeries.C

variable {p : Letters A} {u : Row (Test.tests A) X}
    (Q : Meet.Reading.Sample (Test.tests A) p)
    (hd : Lag.Panel.Displays u (Jet.row (fun _ => i) F s) (k+1))

local notation "U" => Lag.Panel.localWords Q.law u

set_option maxHeartbeats 800000 in
include hd in
theorem sum (he : p = q s i) (hz : ∀ d < k, F s x d i 1 = 0)
    (hs : E ⊆ box n) (hn : n ≤ H) (hN : N+j^2 ≤ H) (hH : H ≤ S s)
    (f : (↥E → A) → ℝ) (v : X → X → Word A (j^2) → Direction) (y : X) :
    coeff k (∑ c ∈ box N, hole U 0 j v x y c f) =
      coeff k (read hH (Spread.packet hN (v x y) *
          Potential.Posterior.crop hn (fun a => C₀ (f (project hs a)))) -
        read (hn.trans hH) (fun a => C₀ (f (project hs a))) *
          read hH (Spread.packet hN (v x y))) := by
  subst p
  refine Eq.trans ?_ (covariance hκ hq F s x i hz hn hH (f ∘ project hs) (Spread.packet hN (v x y)))
  rw [packet,← Finset.sum_attach,map_sum,map_sum]
  refine sum_congr rfl fun c _ => ?_
  have hi : region j c.val E ⊆ box H :=
    union_subset (move_inside c.property hN) (hs.trans (Critical.Cut.box_subset hn))
  exact hd.pair Q x (probe (j := j) c.val f) (translated c.val (v x y))
    hi hH j k (Nat.le_succ k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
