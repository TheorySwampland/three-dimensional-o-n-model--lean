module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Variational
import Mathlib.Tactic

/-! For one hidden sign in a positive homogeneous field, bounds on
the weak flux in each transverse direction imply a variance bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory FixedCenter
open FixedCenter.Large.Projection (Poly ev visible outside mem_outside)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h K : ℝ} {p : Site →+ T}

theorem variance (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hh : 0 < h) (hK : 0 ≤ K)
    {F : (T → Spin N) → ℝ} (hF : Continuous F) (hblind : Large.Sign.Blind 0 F)
    (f : Fin N → (T → Spin N) → T → ℝ)
    (hpair : ∀ ψ ∈ visible T (0 : Fin N) 0, (∫ σ, F σ * flux β p h ψ σ ∂law N β p h) =
      ∑ k ∈ outside (0 : Fin N) 0, ∫ σ, ∑ i, Cylinder.Sign.field β p h σ i * f k σ i * w ψ k σ i ∂law N β p h)
    (hbound : ∀ k : Fin N, k ≠ 0 → ∀ v : (T → Spin N) → T → ℝ, Continuous v →
      (∫ σ, ∑ i, Cylinder.Sign.field β p h σ i * f k σ i * v σ i ∂law N β p h)^2 ≤
       K * ∫ σ, Radial.energy β h p (Cylinder.Sign.field β p h σ) (Cylinder.Sign.conduct β p h σ) (v σ) ∂law N β p h) :
    ProbabilityTheory.variance F (law N β p h) ≤ N.val * K := by
  refine variance_of_test hN hβ hh hF hblind fun ψ hψ => ?_
  let μ := law N β p h
  let s := outside (0:Fin N) 0
  let P (k : Fin N) := ∫ σ, ∑ i, Cylinder.Sign.field β p h σ i * f k σ i * w ψ k σ i ∂μ
  let Q (k : Fin N) := ∫ σ, cost β p h ψ k σ ∂μ
  have hk (k : Fin N) (hk : k ∈ s) : 2 * P k ≤ K + Q k := by
    have hq : 0 ≤ Q k := integral_nonneg (cost_nonneg hβ hh.le p ψ k)
    have hp : P k ^ 2 ≤ K * Q k := hbound k (mem_outside.mp hk).1 (w ψ k) (continuous_w ψ k)
    refine le_of_sq_le_sq ?_ (add_nonneg hK hq)
    nlinarith only [hp, sq_nonneg (K - Q k)]
  rw [hpair ψ hψ, Finset.mul_sum]
  refine (Finset.sum_le_sum hk).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hK) (law_le hβ hh.le p hψ)
  have hs := Finset.card_le_univ s
  rw [Fintype.card_fin] at hs
  exact_mod_cast hs

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
