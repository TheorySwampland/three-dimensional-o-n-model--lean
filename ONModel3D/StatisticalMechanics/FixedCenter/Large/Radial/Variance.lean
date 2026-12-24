module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Range
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Site

/-! The variance of a linear combination of half the squared lengths over a finite
box, uniform-phase-diagram/arm/radial.md, lines 144–151. The constant does not
depend on the box or on the graph beyond the local bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly)

/-- A linear combination of half the squared lengths. -/
def blend {P : Type} [Fintype P] (w : P → ℝ) : MvPolynomial P ℝ := ∑ p, C (w p) * X p

theorem pderiv_blend {P : Type} [Fintype P] [DecidableEq P] (w : P → ℝ) (r : ℝ) (p : P) :
    pderiv p (blend w - C r) = C (w p) := by
  rw [map_sub, pderiv_C, sub_zero, blend, map_sum, Finset.sum_eq_single p]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro q _ hq
    rw [pderiv_C_mul, pderiv_X_of_ne hq, mul_zero]
  · exact fun h => (h (Finset.mem_univ p)).elim

/-- The variance on every box of size at least two. -/
theorem exists_box_variance {N : ℕ+} (hN : 2 ≤ (N : ℕ)) {d : ℕ} {k K c : ℝ} (hk : 0 ≤ k)
    (hc : SpinAt N (d + 2) k (2 * K) c) (hc0 : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ (I E P : Type) [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
      (M : Frame I E P), M.Admissible d k K → 0 < M.pull → ∀ (a : Fin N) (R : ℝ), 2 ≤ R →
      ∀ (w : P → ℝ) (r : ℝ), gauss (N - 1) R (val (blend w - MvPolynomial.C r) * M.moment a 1) = 0 →
        gauss (N - 1) R (val (blend w - MvPolynomial.C r) ^ 2 * M.moment a 1) ≤
          C * M.pull ^ (-(2 / 3) : ℝ) * (∑ p, w p ^ 2) * gauss (N - 1) R (M.moment a 1) := by
  obtain ⟨A, hA, hs⟩ := Frame.exists_site_bound N K
  let c' := min c 1
  have hc' : 0 < c' := lt_min hc0 one_pos
  refine ⟨16 / c' * A, by positivity, ?_⟩
  intro I E P _ _ _ _ _ M hM hp a R hR w r h0
  have hcs : SpinAt N (d + 2) k (2 * K) c' := fun I E _ _ u v J h S hl a b hab x => by
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left c 1) (Finset.sum_nonneg fun i _ => ?_))
      (hc I E u v J h S hl a b hab x)
    refine mul_nonneg (le_trans ?_ (mean_pow_four_le hab hl.coupling_nonneg hl.field_nonneg i))
      (sq_nonneg _)
    positivity
  obtain ⟨b, hab⟩ : ∃ b : Fin N, a ≠ b := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨b, hb⟩ := exists_ne a
    exact ⟨b, hb.symm⟩
  have hR0 : 0 < R := by linarith only [hR]
  let F := blend w - MvPolynomial.C r
  let z := M.moment a 1
  let Λ := gauss (P := P) ((N : ℕ) - 1) R
  let q := M.pull ^ (-(2 / 3) : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hp _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ψ, hψ⟩ := Frame.exists_rate hM.toFerromagnetic hp hN hR0 a h0 hε
  let W := stream R ψ
  let ρ := M.rate a W
  let D (p : P) := (val (pderiv p (W p)) ^ 2 + bump p * val (W p) ^ 2) *
    M.dif a b (Sum.inr p) (Sum.inr p)
  have h1 : c' / 4 * ∑ p, Λ (D p) ≤ Λ (ρ ^ 2 * z) :=
    Frame.gauss_rate_sq hcs hc'.le (min_le_right c 1) hM hk hN hR0 hab ψ
  have hD (p : P) : 0 ≤ Λ (D p) := by
    rw [← map_zero Λ]
    refine gauss_mono fun t ht _ => ?_
    refine mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (bump_nonneg p t) (sq_nonneg _))) ?_
    exact Frame.dif_nonneg hM.toFerromagnetic hab _ _ ht
  let θ := 8 / c'
  have hθ : 0 < θ := by positivity
  have h2 (p : P) : Λ (val (W p * pderiv p F) * M.mag a (Sum.inr p)) ≤
      θ * (A * q) * w p ^ 2 * Λ z + θ⁻¹ * Λ (D p) := by
    have e1 : Λ (val (W p * pderiv p F) * M.mag a (Sum.inr p)) =
        w p * Λ (val (W p) * M.mag a (Sum.inr p)) := by
      refine (congrArg Λ (ContinuousMap.ext fun t => ?_)).trans (LinearMap.map_smul Λ (w p) _)
      rw [pderiv_blend]
      simp only [map_mul, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [val_apply (MvPolynomial.C (w p)), eval_C]
      ring
    rw [e1]
    rcases eq_or_ne (w p) 0 with hw | hw
    · rw [hw, zero_mul]
      have := hD p
      have h5 : 0 ≤ θ⁻¹ * Λ (D p) := mul_nonneg (inv_pos.mpr hθ).le this
      simpa using h5
    · have hw0 : 0 < |w p| := abs_pos.mpr hw
      have h3 := hs I E P M d k hM hp a b hab R hR p (W p) (w p / |w p|) (θ * |w p|)
        (by rw [abs_div, abs_abs, div_self hw0.ne']) (mul_pos hθ hw0)
      rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hw0.le
      have e2 : |w p| * (w p / |w p| * Λ (val (W p) * M.mag a (Sum.inr p))) =
          w p * Λ (val (W p) * M.mag a (Sum.inr p)) := by field_simp
      have e3 : |w p| * (θ * |w p| * (A * q) * Λ z + (θ * |w p|)⁻¹ * Λ (D p)) =
          θ * (A * q) * w p ^ 2 * Λ z + θ⁻¹ * Λ (D p) := by
        rw [← sq_abs (w p)]
        field_simp
      rw [← e2, ← e3]
      exact h4
  have h3 : Λ (val F * (ρ * z)) ≤ θ * (A * q) * (∑ p, w p ^ 2) * Λ z + θ⁻¹ * ∑ p, Λ (D p) := by
    have e1 : Λ (val F * (ρ * z)) = ∑ p, Λ (val (W p * pderiv p F) * M.mag a (Sum.inr p)) :=
      Frame.gauss_rate hN hR0 a ψ F
    rw [e1]
    refine (Finset.sum_le_sum fun p _ => h2 p).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have h4 : Λ ((val F - ρ) ^ 2 * z) = Λ (val F ^ 2 * z) - 2 * Λ (val F * (ρ * z)) + Λ (ρ ^ 2 * z) := by
    have e1 : (val F - ρ) ^ 2 * z = val F ^ 2 * z - (2 : ℝ) • (val F * (ρ * z)) + ρ ^ 2 * z := by
      rw [two_smul]
      ring
    rw [e1, map_add, map_sub, map_smul, smul_eq_mul]
  have h5 : 2 * (θ⁻¹ * ∑ p, Λ (D p)) = c' / 4 * ∑ p, Λ (D p) := by
    simp only [θ]
    rw [inv_div]
    ring
  change Λ ((val F - ρ) ^ 2 * z) ≤ ε at hψ
  change Λ (val F ^ 2 * z) ≤ 16 / c' * A * q * (∑ p, w p ^ 2) * Λ z + ε
  have h6 : 2 * (θ * (A * q) * (∑ p, w p ^ 2) * Λ z) =
      16 / c' * A * q * (∑ p, w p ^ 2) * Λ z := by
    simp only [θ]
    ring
  linarith only [hψ, h1, h3, h4, h5, h6]


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
