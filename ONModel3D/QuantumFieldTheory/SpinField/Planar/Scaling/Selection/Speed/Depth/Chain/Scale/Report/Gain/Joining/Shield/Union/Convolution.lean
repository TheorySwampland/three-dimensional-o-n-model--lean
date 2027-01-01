module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Actual

/-! Multiply the two true paid coefficients and restore the global power. The global operation uses the same two disjoint registers. -/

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

def output (n : ℕ) := jointEnd (marked I) (marked J)
  (complete F u r X) (complete F u r Y) n

def product (a : ℕ) :=
  ∑ i ∈ range (a+1), N.product (coeff (I.recipe S) P (1,v) i) (coeff (J.recipe S) Q (1,v) (a-i))

theorem convolution (hi : I.Natural) (hj : J.Natural) {a : ℕ} (ha : a ≤ n) :
    Precision.Shuffle.coefficient t (output I J n) (merged I J P Q t v n) a =
      t^a • product I J S P Q v a := by
  have hh := preserves (marked I) (marked J)
    (complete F u r X) (complete F u r Y) n
  unfold output merged
  rw [hh.factor t _ _ ha,Precision.Shuffle.series,Precision.Shuffle.splitAt,product,smul_sum]
  refine sum_congr rfl fun i h => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp h)
  rw [actual I S P t v hi (hl.trans ha),actual J S Q t v hj ((Nat.sub_le a i).trans ha),
    map_smul (pair (Fiber F u r X) (Fiber F u r Y)),LinearMap.smul_apply,map_smul,smul_smul,← pow_add,Nat.add_sub_of_le hl]
  rfl

theorem weighted (hi : I.Natural) (hj : J.Natural) {a j : ℕ} (ha : a ≤ n)
    (φ : N (Fiber F u r X × Fiber F u r Y) →ₗ[ℝ] ℝ)
    (L : ℕ → ℕ → N (Mark F u r X × Mark F u r Y) →ₗ[ℝ] ℝ)
    (hr : ∀ k ≤ a, ∀ x, φ (output I J n k x) = L k j x) :
    t^a * φ (product I J S P Q v a) =
      weightedRead L (merged I J P Q t v n) t a j := by
  rw [← smul_eq_mul,← map_smul,← convolution I J S P Q t v hi hj ha]
  exact Precision.Shuffle.weighted t _ _ φ L hr

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
