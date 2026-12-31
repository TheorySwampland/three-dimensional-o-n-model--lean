module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Unchanged
import Mathlib.Tactic.Positivity

/-! The same graph tensor is evaluated at every degree. For the
power estimate only activated letters consume the private floor.
No joint measurability of branch representatives over graphs is used. -/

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

variable [IsProbabilityMeasure μ] {Q : Ω → I → Law Z} {q : Law (I → Z)}
    {c δ : ℝ} {g : (I → Z) → ℝ} {l : ℕ}

def rate (F : Frame κ) (c : ℝ) := c - Real.log (markPrice F.ratio.val)

theorem bound (hq : Base μ Q q δ) (hf : ∀ v, g v ∈ Set.Icc 0 1)
    (J : Finset I) (z : I → Z) (hj : J.card ≤ l)
    (ha : 0 < η.val) (hc : 0 < c)
    (h : Precision.Forest.Control F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val)) (hu : u ≤ 2)
    (hl : Second μ T.leg) (hg : Second μ T.gap)
    (ht : ∀ i, Precision.Forest.Tree T μ F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val) (picture (A.family w i)) (absolute (X i)))
    (hi : Integrable (∏ i, Precision.Forest.reading F.protect F.ratio.val (picture (A.family w i))
      (absolute (X i)) none) μ)
    (hx : ∀ i, Limited F.protect F.ratio.val c (A.family w i) (X i)) :
    |entry μ F.protect F.ratio.val univ (A.family w) X Q J z g| ≤
      (2 * (q.mean g)^(η.val / (η.val + rate F c)) * (δ⁻¹)^l) * totalPrice F u r P η w := by
  have hb : 0 < rate F c := sub_pos.mpr ((Real.log_nonpos h.decay.le h.upper).trans_lt hc)
  by_cases hp : 0 < q.mean g
  · obtain ⟨M,_,he⟩ := cut_price ha hb hp (q.mean_le fun v => (hf v).2)
    have hh := high A w X h hu hl hg ht hi Q J z (g := g) (fun v => by
      rw [abs_of_nonneg (hf v).1]
      exact (hf v).2)
    rw [← Real.norm_eq_abs] at hh ⊢
    have hr := hq.atom hf J z hj
      (∏ i, Precision.Forest.reading F.protect F.ratio.val (picture (A.family w i))
        (X i) none) rfl ha hb (totalPrice_pos w).le hh (fun ω => by
          rw [Real.norm_eq_abs]
          exact low A w X h hc.le hx ω) M
    rwa [he,← mul_assoc] at hr
  rw [zero_test hf hp]
  simp only [Precision.Forest.entry,Law.mean_const,zero_mul,integral_zero,abs_zero]
  have := hq.positive
  exact mul_nonneg (by positivity) (totalPrice_pos (η := η) w).le

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
