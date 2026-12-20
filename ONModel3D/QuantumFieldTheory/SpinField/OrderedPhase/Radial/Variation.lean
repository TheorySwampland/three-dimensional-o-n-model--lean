module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.PairVariation
import Mathlib.Tactic.Ring

/-! The covariance formula of embedding/association/longitudinal.md, lines 40–49,
used in continuity/small.md, lines 62–66. Sum the coordinate rotations over
the complementary sets of axes. The dimension factor comes from the sum
of their cardinalities, and the constant term drops out of the covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Hidden (far)
open Critical.Cut (continuous_cross)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x a : Site} {F : Spin N → ℝ}

private theorem sum_pairs (A : Finset (Fin N)) (f g : Fin N → ℝ) :
    (∑ p ∈ Aᶜ ×ˢ A, f p.1 * g p.2) = (∑ i ∈ Aᶜ, f i) * ∑ j ∈ A, g j := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

private theorem sum_pair_squares (A : Finset (Fin N)) (x : Site) (σ : SpinConfiguration N) :
    (∑ p ∈ Aᶜ ×ˢ A, ((σ x).val p.2 ^ 2 - (σ x).val p.1 ^ 2)) =
      (N.val : ℝ) * dot A x x σ - A.card := by
  let f (k : Fin N) := (σ x).val k ^ 2
  have h (S : Finset (Fin N)) : (∑ k ∈ S, f k) = dot S x x σ := by
    simp only [f, sq, dot]
  have hc : (A.card : ℝ) + (Aᶜ.card : ℝ) = N.val := by
    exact_mod_cast (Finset.card_add_card_compl A).trans (Fintype.card_fin _)
  rw [Finset.sum_sub_distrib]
  have hl := sum_pairs A (fun _ => 1) f
  have hr := sum_pairs A f (fun _ => 1)
  simp only [one_mul, mul_one, Finset.sum_const, nsmul_eq_mul, h] at hl hr
  change (∑ p ∈ Aᶜ ×ˢ A, f p.2) - (∑ p ∈ Aᶜ ×ˢ A, f p.1) = _
  rw [hl, hr, dot_compl, ← hc]
  ring

theorem covariance_variation (hg : IsGibbsState β ν) (A : Finset (Fin N)) (hxa : x ≠ a)
    (hF : Continuous F) :
    (N.val : ℝ) * covariance (dot A x x) (fun σ => F (σ a)) ν.toMeasure =
      β * ∑ e ∈ incidentBonds {x}, covariance (fun σ =>
        (1 - dot A x x σ) * dot A x (far x e) σ - dot A x x σ * dot Aᶜ x (far x e) σ)
        (fun σ => F (σ a)) ν.toMeasure := by
  let P := Aᶜ ×ˢ A
  let X (σ : SpinConfiguration N) := F (σ a)
  let U (k : Fin N) (σ : SpinConfiguration N) := (σ x).val k ^ 2
  let V (k : Fin N) (e : LatticeBond) (σ : SpinConfiguration N) :=
    (σ x).val k * (σ (far x e)).val k
  let L (p : Fin N × Fin N) (σ : SpinConfiguration N) := U p.2 σ - U p.1 σ
  let R (p : Fin N × Fin N) (σ : SpinConfiguration N) :=
    ∑ e ∈ incidentBonds {x}, (U p.1 σ * V p.2 e σ - U p.2 σ * V p.1 e σ)
  let B (e : LatticeBond) (σ : SpinConfiguration N) :=
    (1 - dot A x x σ) * dot A x (far x e) σ - dot A x x σ * dot Aᶜ x (far x e) σ
  have hX : MemLp X 2 ν.toMeasure :=
    (hF.comp (continuous_apply a)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hU (k : Fin N) : Continuous (U k) :=
    ((EuclideanSpace.proj k).continuous.comp (continuous_spin N x)).pow 2
  have hV (k : Fin N) (e : LatticeBond) : Continuous (V k e) := continuous_cross k k x (far x e)
  have hL (p) : Continuous (L p) := (hU _).sub (hU _)
  have hR (p) : Continuous (R p) := continuous_finsetSum _ fun e _ =>
    ((hU _).mul (hV _ e)).sub ((hU _).mul (hV _ e))
  have hB (e) : Continuous (B e) :=
    ((continuous_const.sub (continuous_dot A x x)).mul (continuous_dot A x (far x e))).sub
      ((continuous_dot A x x).mul (continuous_dot Aᶜ x (far x e)))
  have hs : covariance (fun σ => ∑ p ∈ P, L p σ) X ν.toMeasure =
      β * covariance (fun σ => ∑ p ∈ P, R p σ) X ν.toMeasure := by
    rw [covariance_fun_sum_left' (X := L) (fun p _ =>
        (hL p).memLp_of_hasCompactSupport (.of_compactSpace _)) hX,
      covariance_fun_sum_left' (X := R) (fun p _ =>
        (hR p).memLp_of_hasCompactSupport (.of_compactSpace _)) hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hij : p.1 ≠ p.2 := fun he => Finset.mem_compl.mp hi (he.symm ▸ hj)
    exact pair_variation_covariance hg hij hxa hF
  have hl (σ) : (∑ p ∈ P, L p σ) = (N.val : ℝ) * dot A x x σ - A.card :=
    sum_pair_squares A x σ
  have hr (σ) : (∑ p ∈ P, R p σ) = ∑ e ∈ incidentBonds {x}, B e σ := by
    unfold R
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hu (S : Finset (Fin N)) : (∑ k ∈ S, U k σ) = dot S x x σ := by
      simp only [U, sq, dot]
    have hv (S : Finset (Fin N)) : (∑ k ∈ S, V k e σ) = dot S x (far x e) σ := rfl
    rw [Finset.sum_sub_distrib, sum_pairs A (fun k => U k σ) (fun k => V k e σ)]
    simp only [mul_comm (U _ σ) (V _ e σ)]
    rw [sum_pairs A (fun k => V k e σ) (fun k => U k σ), hu, hu, hv, hv, dot_compl]
    exact congrArg (_ - ·) (mul_comm _ _)
  have hN : MemLp (fun σ => (N.val : ℝ) * dot A x x σ) 2 ν.toMeasure :=
    ((continuous_dot A x x).const_mul _).memLp_of_hasCompactSupport (.of_compactSpace _)
  simp only [hl, hr] at hs
  rw [covariance_fun_sub_left hN (memLp_const _) hX, covariance_const_left,
    sub_zero, covariance_const_mul_left, covariance_fun_sum_left' (X := B)
      (fun e _ => (hB e).memLp_of_hasCompactSupport (.of_compactSpace _)) hX] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
