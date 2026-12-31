module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Leave the entire gap charge on the physical estimate. The additional
exponential charge on the number of endpoints and marks is then free
for truncating a tensor of graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Precision.Forest
open MeasureTheory Network Network.Flow Network.Diagram
open Acceleration.Support (Fiber)
open UniqueCFT.Report (Law)
open Real (exp)

variable {κ : Type} {F : Frame κ} {u v r s L K : ℝ} {n : ℕ}
    {P : Fin n → Finset Site} {Y : Finset Site} {η : Wide}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {μ : Measure Ω} {T : Precision.Forest.Layout Volume.Space Ω}
    (A : Acceleration.Support.Layout F u v r s P Y)
    (w : ∀ i, Fiber F u r (P i))
    (X : ∀ i, Branch (form (kinds (A.family w i))) → Ω → ℝ)

def complexity (f : Flow.Family) : ℝ := 1 + f.1 + Flow.count f.2

def total := ∑ i, complexity (A.family w i)

theorem split (C ρ η ε D : ℝ) (f : Flow.Family) :
    scaleWeight C ρ 0 ε D f =
      scaleWeight C ρ η ε D f * exp (-(η * complexity f)) := by
  rw [scaleWeight,scaleWeight,mul_assoc _ (exp _) (exp _),← Real.exp_add]
  unfold complexity
  congr 2
  ring

theorem high
    (h : Precision.Forest.Control F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val)) (hu : u ≤ 2)
    (hl : Second μ T.leg) (hg : Second μ T.gap)
    (ht : ∀ i, Precision.Forest.Tree T μ F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val) (picture (A.family w i)) (absolute (X i)))
    (hi : Integrable (∏ i, Precision.Forest.reading F.protect F.ratio.val (picture (A.family w i))
      (absolute (X i)) none) μ)
    (Q : Ω → I → Law Z) (J : Finset I) (z : I → Z) {g : (I → Z) → ℝ}
    (hf : ∀ v, |g v| ≤ 1) :
    |entry μ F.protect F.ratio.val univ (A.family w) X Q J z g| ≤
      totalPrice F u r P η w * exp (-(η.val * total A w)) := by
  have hA := zero_le_one.trans h.outer.le
  have hL : L ≤ F.protect := by linarith only [h.radius,h.margin]
  have he := entry_le (X := fun i => X i) (w := A.family w) (S := univ)
    (D := fun i => (A.scale i).val*2) h (le_refl 0) hl hg
    (fun i _ => registration A w hA hL hu i) (separated A w hA h.margin)
    (fun i _ => ht i) hi Q J z hf
  refine he.trans_eq ?_
  rw [totalPrice,total,Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [split _ _ η.val,← price_place F η.val (A.center i) (A.scale i) (w i).val]
  rfl

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
