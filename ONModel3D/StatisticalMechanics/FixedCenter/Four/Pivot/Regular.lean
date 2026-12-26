module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Action

/-! Regularity and independent sign changes of the weights. A
Gaussian observation has no effect on the free transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

open RealPair (flip Blind)

variable {T : Type} [Fintype T] [AddCommGroup T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

omit [AddCommGroup T] in
theorem weight_smooth (a b : Fin N) (s : ℝ) :
    ContDiff ℝ 1 (Wick.weight (B (T := T) a b s)) := by
  unfold Wick.weight Gaussian.damp Gaussian.cost Stiffness.Predict.flatten
  fun_prop

theorem g_smooth (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) :
    ContDiff ℝ 1 (g β p a b s h) :=
  contDiff_const.mul (weight_smooth _ _ _)

theorem f_smooth (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
    (S : Finset T) (ξ : S → ℝ) : ContDiff ℝ 1 (f β p a b s h c S ξ) := by
  refine (g_smooth _ _ _ _ _ _).mul ?_
  unfold Noise.phi ProbabilityTheory.gaussianPDFReal
  fun_prop

omit [AddCommGroup T] in
theorem penalty_blind (a b : Fin N) (s : ℝ) (d : Fin N) :
    Blind d (penalty (T := T) a b s) := by
  intro ε y
  refine sum_congr rfl fun i _ => congrArg (load s i * ·) ?_
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = d
  · subst k
    rw [RealPair.flip_sq]
  · rw [RealPair.flip_ne ε y i hk]

theorem g_blind (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (d : Fin N) :
    Blind d (g β p a b s h) := by
  intro ε y
  simp only [g, weight_eq, penalty_blind a b s d ε y]

theorem f_blind_of_ne (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (hdc : d ≠ c)
    (S : Finset T) (ξ : S → ℝ) : Blind d (f β p a b s h c S ξ) := by
  intro ε y
  simp only [f, g_blind β p a b s h d ε y, RealPair.flip_ne ε y _ hdc.symm]

theorem f_blind (β : ℝ) (p : Site →+ T) (a : Fin N) (s h : ℝ) (hbc : b ≠ c)
    (S : Finset T) (ξ : S → ℝ) : Blind b (f β p a b s h c S ξ) :=
  f_blind_of_ne β p a b s h hbc S ξ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
