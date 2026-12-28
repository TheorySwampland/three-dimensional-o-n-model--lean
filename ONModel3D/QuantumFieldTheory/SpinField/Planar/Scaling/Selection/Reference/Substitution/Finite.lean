module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Polynomial
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Polynomial outer substitution on real analytic germs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution

open Filter Finset MvPowerSeries
open UniqueCFT.Rigidity.Approx
open scoped Topology

variable {ι : Type} [Fintype ι]
    {p q : MvPowerSeries ι ℝ} {f g : (ι → ℝ) → ℝ}

variable {σ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    {P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ}
    {Q : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ)}
    {Y : (ι → ℝ) → σ → ℝ} {N : ℕ}

def coordinate (Q : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ)) (i : σ) :=
  taylor ((ContinuousLinearMap.proj i).compFormalMultilinearSeries Q)

omit [Fintype σ] [DecidableEq σ] in
theorem coordinate_zero (hz : Q 0 = 0) (i : σ) : constantCoeff (coordinate Q i) = 0 := by
  rw [coordinate,← coeff_zero_eq_constantCoeff_apply,coeff_taylor _ (map_zero Finsupp.degree)]
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',hz,_root_.zero_apply,
    map_zero,sum_const_zero]

omit [DecidableEq σ] in
theorem coordinate_realizes (h : HasFPowerSeriesAt Y Q 0) (i : σ) :
    Realizes (coordinate Q i) (fun x => Y x i) := by
  obtain ⟨_,hr⟩ := h
  exact realizes (((ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ).comp_hasFPowerSeriesOnBall
    hr).hasFPowerSeriesAt)

/-- Polynomial on the outside, a convergent power series on the inside.
Evaluation and formal substitution agree on each ordered monomial. -/
theorem polynomial (hP : ∀ n, N ≤ n → P n = 0)
    (hQ : HasFPowerSeriesAt Y Q 0) (hz : Q 0 = 0) :
    taylor (P.comp Q) = subst (coordinate Q) (taylor P) := by
  have h₀ : Y 0 = 0 := by rw [← hQ.coeff_zero 0,hz]; rfl
  have hp : HasFPowerSeriesAt P.sum P (Y 0) := by
    rw [h₀]
    exact (P.hasFiniteFPowerSeriesOnBall_of_finite hP).hasFPowerSeriesAt
  refine (realizes (hp.comp hQ)).unique ?_
  have hs := hasSubst_of_constantCoeff_zero (coordinate_zero hz)
  have hc (c : ℝ) : substAlgHom hs (C c : MvPowerSeries σ ℝ) = C c := by
    rw [substAlgHom_apply,subst_C]
  rw [finite_words P hP,← substAlgHom_apply hs]
  simp only [map_sum,map_mul,map_prod,substAlgHom_X,hc,Function.comp_def,P.sum_of_finite hP,
    FormalMultilinearSeries.partialSum,diagonal_words]
  refine Realizes.sum _ fun n _ => Realizes.sum _ fun w _ => ?_
  exact (Realizes.const _).mul (Realizes.prod _ fun i _ => coordinate_realizes hQ (w i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
