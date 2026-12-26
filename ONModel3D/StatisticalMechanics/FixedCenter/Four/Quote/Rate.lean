module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Raw
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Scalar
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Integrable

/-! The integrable majorant for each entry of the rotation identity
and its payment on the underlying sampled set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote

open MeasureTheory Finset Moderate Cost
open Chance (selected source)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b c d : Fin N}
  {H : Space N T → ℝ} {h t κ : ℝ} {r : T → Bool}

def rate (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h t : ℝ) (r : T → Bool)
    (i j : selected r) :=
  if i = j then
    Price.integrand (selected r) (Record.law H) (signal c) t (Cost.harmonic hab H univ i)
      (Price.raw h t (diagTest b i) r) i i
  else
    Price.integrand (selected r) (Record.law H) (signal c) t (plane hab H univ i j)
      (Price.raw h t (pairTest b d i j) r) i j

def charge (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h t κ : ℝ) (r : T → Bool)
    (i j : selected r) (x : selected r → ℝ) :=
  factor κ * rate hab H c d h t r i j x

theorem integral_rate (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h t : ℝ)
    (r : T → Bool) (i j : selected r) :
    (∫ x, rate hab H c d h t r i j x) = payment hab H c d h t r i j := by
  unfold rate payment
  by_cases he : i = j
  · subst j
    simp only [ite_true, Price.price, dite_eq_left (And.intro i.property i.property)]
  · have hn : (i : T) ≠ (j : T) := fun e => he (Subtype.ext e)
    rw [ite_eq_right he, ite_eq_right hn, Price.price, dite_eq_left ⟨i.property,j.property⟩]

theorem sum_charge (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h t κ : ℝ)
    (r : T → Bool) :
    4 * (∑ i, ∑ j, ∫ x, charge hab H c d h t κ r i j x) =
      32 * (1 + 1/κ) * ∑ i ∈ selected r, ∑ j ∈ selected r, payment hab H c d h t r i j := by
  simp only [charge, integral_const_mul, integral_rate, ← mul_sum]
  rw [← mul_assoc, show 4 * factor κ = 32 * (1 + 1/κ) by unfold factor; ring]
  congr 1
  refine Eq.trans ?_ (sum_attach (selected r)
    (fun i => ∑ j ∈ selected r, payment hab H c d h t r i j))
  exact sum_congr rfl fun i _ => sum_attach _ (payment hab H c d h t r i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote
end
