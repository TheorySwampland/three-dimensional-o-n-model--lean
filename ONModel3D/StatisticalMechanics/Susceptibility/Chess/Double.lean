module

public import ONModel3D.StatisticalMechanics.Susceptibility.Chess.Copy

/-! Doubling one side of the arrangement squares the current lower bound.
The final translation aligns the new rectangle with the origin so the
same reflection-positivity estimate can be applied at the next stage. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess

open MeasureTheory PhaseDiagram PhaseDiagram.Periodic StatMech.FrontierA
open Board (Piece value)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {k R m : ℕ} {w : Fin 3 → ℕ} {d : Fin 3}

section Product

variable {ι : Type} [Fintype ι] {F : ι → Piece k R}

theorem product_copies (β : ℝ) (i j : Fin N) (F : ι → Piece k R)
    (t : DyadicTorus k) (d : Fin 3) (σ : Config N k) :
    product β i j (copies F t d) σ =
      product β i j F (torusShift t σ) *
      product β i j F (torusShift t σ ∘ isingTorusReflectSite d) := by
  rw [product, Fintype.prod_sum_type]
  simp only [copies, Sum.elim_inl, Sum.elim_inr, Board.value_shift, Board.value_mirror]
  rfl

theorem mean_copies (hβ : 0 ≤ β) (i j : Fin N)
    (hf : Fits w F) (hw : w d ≤ 2^(k+1)) (t : DyadicTorus k) :
    (mean β i j F)^2 ≤ mean β i j (copies F t d) := by
  have hc := continuous_product β i j F
  have hg : Continuous fun σ : Config N k =>
      product β i j F σ * product β i j F (σ ∘ isingTorusReflectSite d) :=
    hc.mul (hc.comp (continuous_pi fun x => continuous_apply (isingTorusReflectSite d x)))
  apply (mean_square_le hβ i j hf hw).trans_eq
  rw [mean]
  simp only [product_copies]
  exact ((stationary_torusLaw N β (dyadicProjection k)).integral_shift t hg).symm

end Product

theorem Attained.double {P : Piece k R} (ha : Attained β i j P w m)
    (hβ : 0 ≤ β) (d : Fin 3) (hw : w d ≤ 2^(k+1)) :
    Attained β i j P (twice w d) (m + m) := by
  obtain ⟨F,hs,hf,hl⟩ := ha
  refine attained_of_equiv finSumFinEquiv.symm (copies F (offset k w d) d)
    (separate_copies hf hw hs _) (fits_copies hf hw) ?_
  have h₀ : 0 ≤ Board.average β i j P :=
    integral_nonneg (Board.value_nonneg hβ i j P)
  rw [pow_add, ← sq]
  exact (pow_le_pow_left₀ (pow_nonneg h₀ m) hl 2).trans (mean_copies hβ i j hf hw _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess
