module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Average

/-! Exact decomposition of the integrated slope budget, and the two
radius comparisons after division by the common normalizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

open MeasureTheory Outer LeeYang PhaseDiagram

variable {N : ℕ+} {l r : ℝ}

theorem expectation {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {P : Table N V E} {D : ℝ} (hN : 6 ≤ N.val) (h : Network P.u P.v P.J D)
    (hl : 1 ≤ l) (hl' : l < 2) (hr : 0 < r) (k : ℝ) (K : ℕ) :
    let g := fun η => Charge.budget P.u P.v P.J P.s (P.total η) l r k K
    Integrable g P.γ ∧ (∫ η, g η ∂P.γ) =
      k^(1-l)*retainedCost P l r + discardedCost P r +
        r^(-l)*(tailCost P K + Real.exp (-(K:ℝ))*Fintype.card V) := by
  let c := Real.exp (-(K:ℝ)) * Fintype.card V
  have hi := (int_retained h hN hl hl' r).const_mul (k^(1-l))
  have hj := int_discarded h hN hr
  have hk := (int_tail h K).add (integrable_const c)
  have hu := hk.const_mul (r^(-l))
  simp only [budget_eq]
  refine ⟨(hi.add hj).add hu, ?_⟩
  have ha := integral_add' (hi.add hj) hu
  rw [integral_add' hi hj, integral_const_mul, integral_const_mul, integral_add' (int_tail h K)
    (integrable_const c), integral_const, probReal_univ, one_smul] at ha
  exact ha

theorem moment (hN : 6 ≤ N.val) (D : ℝ) (hl : 1 ≤ l) (hl' : l < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {P : Table N V E}, Network P.u P.v P.J D → ∀ (K : ℕ) {r : ℝ}, 0 < r → r ≤ 1 →
      retainedCost P l r ≤ C*(1+(K:ℝ))^(4*(N.val+1))*drift P +
        C*r^(-l)*(tailCost P K + Real.exp (-(K:ℝ))*Fintype.card V) ∧
      discardedCost P r ≤ C*(1+(K:ℝ))*r*Fintype.card V + C*tailCost P K := by
  obtain ⟨C,hC,hc⟩ := Moment.bound hN D hl hl'
  refine ⟨C,hC,?_⟩
  intro V E _ _ _ P h K r hr hr'
  obtain ⟨h₁,h₂⟩ := hc P.axes h P.s K hr hr'
  have ha : retainedCost P l r * P.Z =
      ∫ η, P.w η * retained P.u P.v P.J P.s (P.total η) l r ∂prior V N :=
    (integral_outer P _).symm
  have hb : discardedCost P r * P.Z =
      ∫ η, P.w η * discarded P.u P.v P.J P.s (P.total η) r ∂prior V N :=
    (integral_outer P _).symm
  have ht : tailCost P K * P.Z =
      ∫ η, P.w η * tail P.u P.v P.J P.s (P.total η) K ∂prior V N :=
    (integral_outer P _).symm
  constructor
  · refine le_of_mul_le_mul_right ?_ P.Z_pos
    rw [ha]
    refine h₁.trans_eq ?_
    rw [mul_add, add_mul, mul_assoc _ (drift P), ← integral_shift P, mul_assoc (C*r^(-l)),
      add_mul, ht]
    rw [mul_assoc (Real.exp _)]
    rfl
  · refine le_of_mul_le_mul_right ?_ P.Z_pos
    rw [hb]
    refine h₂.trans_eq ?_
    rw [add_mul, mul_assoc _ (Fintype.card V : ℝ), mul_assoc C (tailCost P K), ht]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
