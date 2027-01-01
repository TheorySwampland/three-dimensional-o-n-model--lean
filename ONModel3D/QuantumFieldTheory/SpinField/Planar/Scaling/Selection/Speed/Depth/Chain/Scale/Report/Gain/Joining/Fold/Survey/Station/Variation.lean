module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Product

/-! Turn the discrepancy on bounded observations into full variation, preserving every base fiber before the exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference WordJet
open Radial.Magnetic.Word.Random (Kernel)
open Radial.Magnetic.Word.Ring (swap exchange)
open UniqueCFT.Report (Law)
open scoped Classical

variable {B I J : Type} [Fintype B] [Fintype I] [Fintype J] {ε : ℝ}
    {q : B × I × J → ℝ}

theorem variation {Ω : Type} [Fintype Ω] {p r : Ω → ℝ}
    (h : ∀ g : Ω → ℝ, (∀ x, |g x| ≤ 1) →
      |(∑ x, p x * g x) - ∑ x, r x * g x| ≤ ε) :
    ∑ x, |p x - r x| ≤ ε := by
  let g (x : Ω) := if 0 ≤ p x - r x then (1:ℝ) else -1
  have hu (x) : |g x| ≤ 1 := by unfold g; split <;> simp
  have he (x) : |p x - r x| = p x * g x - r x * g x := by
    rw [← sub_mul]
    unfold g
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  rw [sum_congr rfl (fun x _ => he x),sum_sub_distrib]
  exact (le_abs_self _).trans (h g hu)

theorem product_mix (hq : ∀ t, 0 ≤ q t) (U : Kernel B I)
    (h : ∀ f : B × I × J → ℝ, (∀ t, |f t| ≤ 1) →
      |(∑ t, q t * f t) - ∑ t, q t * average U f t| ≤ ε) :
    WordJet.Shield.mix univ q Prod.fst Radial.Magnetic.Word.Ring.swap (4*ε) := by
  refine Radial.Magnetic.Word.Ring.exchange.mix (product_preserved q U) (fun t _ => hq t) ?_
    (fun t _ => product_base q U t) (variation ?_)
  · exact fun _ _ => mul_nonneg (U.nonneg ..) (sum_nonneg fun _ _ => hq _)
  intro f hf
  rw [product_test]
  exact h f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
