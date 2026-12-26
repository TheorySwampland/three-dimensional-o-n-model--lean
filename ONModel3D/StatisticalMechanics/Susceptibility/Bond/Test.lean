module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Region

/-! Embed a fixed finite signed test in any larger free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond

open MeasureTheory Finset
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {f q : I → ℝ}

variable {S Λ : Finset Site} {β : ℝ}

/-- The quadratic test on a prescribed finite set, with both endpoint sums ordered. -/
def test (S : Finset Site) (w : Site → ℝ) (K : Site → Site → ℝ) :=
  ∑ x ∈ S, w x * ∑ y ∈ S, w y * K x y

def localize (S Λ : Finset Site) (w : Site → ℝ) (x : ↥Λ) :=
  if x.val ∈ S then w x.val else 0

theorem sum_localize (hs : S ⊆ Λ) (w f : Site → ℝ) :
    (∑ x : ↥Λ, localize S Λ w x * f x.val) = ∑ x ∈ S, w x * f x := by
  have hf : Λ.filter (fun x => x ∈ S) = S := by
    ext x
    rw [mem_filter,and_iff_right_of_imp (fun h => hs h)]
  have he := sum_attach Λ (fun x => (if x ∈ S then w x else 0) * f x)
  rw [attach_eq_univ] at he
  refine he.trans ?_
  simp only [ite_mul,zero_mul,← sum_filter,hf]

theorem variance_localize (hs : S ⊆ Λ) (hβ : 0 ≤ β) (q : ↥Λ → ℝ)
    (K : Site → Site → ℝ)
    (h : ∀ x y, response (freeGraph hβ Λ) q x y = K x.val y.val) (w : Site → ℝ) :
    variance (freeGraph hβ Λ) (localize S Λ w) q = test S w K := by
  have he (x : ↥Λ) : spread (freeGraph hβ Λ) (localize S Λ w) q x =
      ∑ y ∈ S, w y * K x.val y := by
    simp only [spread,h]
    exact sum_localize hs w (K _)
  simp only [variance,he]
  exact sum_localize hs w (fun x => ∑ y ∈ S, w y * K x y)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond
end
