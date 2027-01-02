module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Unseen

/-! The law of the unassigned coordinates is the restriction of the original private product, so pinning incurs no conditional division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset
open UniqueCFT.Report (Law splice)
open scoped Classical
variable {A : Type} [Fintype A] {M : Finset Site}

theorem masked_indicator (Q : ↥M → Law A) (a p : ↥M → A) (J : Finset ↥M) :
    (Law.array Q).mean (fun y => indicator p (splice J a y)) =
      if ∀ i ∈ J, a i = p i then (Law.array (Q ∘ place M J)).mass (p ∘ place M J)
      else 0 := by
  by_cases h : ∀ i ∈ J, a i = p i
  · rw [ite_eq_left h,← indicator_mean]
    refine Eq.trans ?_ ((Precision.restrict_array Q (place M J)).mean (indicator (p ∘ place M J)))
    exact congrArg (Law.array Q).mean (funext fun y => by
      simp only [indicator,splice_word,and_iff_right h])
  rw [ite_eq_right h]
  have he (y : ↥M → A) : indicator p (splice J a y) = 0 :=
    ite_eq_right fun he => h ((splice_word _ _ _).mp he).1
  simp only [Law.mean,he,mul_zero,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
