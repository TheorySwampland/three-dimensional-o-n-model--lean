module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Pair
import Mathlib.Tactic.Positivity

/-! Compare two products of localized readings in the exterior and enlarge from the actual word length to a shared length bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1200000

open Critical MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Meet.Marker (word)
open TreeJet.Replace (localize word_bounded)
open Relay.Relative (CutPrice ClearAt)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} [Fintype I] {z : I → Site} {a : I → ℕ}
    {f g : I → Observable} {X : Observable} {l n : ℕ} {η c D : ℝ}

theorem price_word (h : Relative.Comparison a f g D η)
    (hν : IsFreeBoundaryState betaChi ν) (he : 0 ≤ η) (hc : 0 < c) (ht : CutPrice c)
    (hz : ClearAt z a n) (hx : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hl : Fintype.card I ≤ l) :
    |∫ σ, (word univ (localize z f) - word univ (localize z g)) σ * X σ ∂ν.toMeasure| ≤
      l*(c*(c*η*(max 1 (c*D))^l))*prediction X n := by
  have hf := word_bounded (s := univ) fun i _ => h.left.local_bounded z i
  have hg := word_bounded (s := univ) fun i _ => h.right.local_bounded z i
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub ((hf.mul hx).integrable ν) ((hg.mul hx).integrable ν)]
  refine (Relative.comparison_price h hν hc ht hz hx hs).trans
    (mul_le_mul_of_nonneg_right ?_ (prediction_nonneg ..))
  have hm := le_max_left 1 (c*D)
  refine mul_le_mul (Nat.cast_le.mpr hl) ?_ (by positivity) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hm hl) (by positivity)) hc.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
