module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Partition
public import IsingI.Barrier.GKS
import NonzeroQFT.SelectionAssociationFinite

/-! The truncated two-point function of a finite Ising ferromagnet does not
increase when a nonnegative field is raised at any set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {h k : V → ℝ}

theorem difference_nonneg (hJ : ∀ i j, 0 ≤ J i j) (i j : V) (τ : V → Bool) :
    0 ≤ difference J i j τ := by
  refine mul_nonneg (mul_nonneg ?_ ?_)
    (IsingI.Barrier.correlation_nonneg (outerCoupling_nonneg hJ τ) i j)
  · exact sub_nonneg.mpr (sgn_le_one _)
  · exact sub_nonneg.mpr (sgn_le_one _)

theorem difference_anti (hJ : ∀ i j, 0 ≤ J i j) (i j : V) : Antitone (difference J i j) := by
  intro τ ρ ht
  have hs (x : V) : 1 - sgn (ρ x) ≤ 1 - sgn (τ x) := sub_le_sub_left (sgn_mono (ht x)) 1
  have hp (ξ : V → Bool) (x : V) : 0 ≤ 1 - sgn (ξ x) := sub_nonneg.mpr (sgn_le_one _)
  exact mul_le_mul (mul_le_mul (hs i) (hs j) (hp ρ j) (hp τ i))
    (IsingI.Barrier.correlation_mono_coupling (outerCoupling_nonneg hJ ρ)
      (outerCoupling_anti hJ ht) i j)
    (IsingI.Barrier.correlation_nonneg (outerCoupling_nonneg hJ ρ) i j)
    (mul_nonneg (hp τ i) (hp τ j))

/-- Truncated two-point functions decrease in every nonnegative field. -/
theorem truncated_anti_field (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hhk : h ≤ k)
    (i j : V) : truncated J k i j ≤ truncated J h i j := by
  let c : ℝ := Fintype.card (V → Bool)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let r (τ : V → Bool) : ℝ := agreement J k τ / agreement J h τ
  have hr (τ : V → Bool) : r τ * agreement J h τ = agreement J k τ :=
    div_mul_cancel₀ _ (agreement_pos J h τ).ne'
  have H := ConstructiveQFT.Model.Ising3D.ScalingLimit.sum_mul_le_of_logSupermodular
    (fun τ => (agreement_pos J h τ).le) (agreement_lattice hJ hh)
    (agreement_ratio hJ hh hhk) (difference_anti hJ i j).neg
  have e1 : ∑ τ, r τ * agreement J h τ = c * part J k ^ 2 := by
    simp only [hr, sum_agreement, c]
  have e2 (l : V → ℝ) : ∑ τ, agreement J l τ * difference J i j τ =
      2 * (c * part J l ^ 2) * truncated J l i j := sum_agreement_mul J l i j
  have e3 : ∑ τ, (-difference J i j) τ * agreement J h τ =
      -(2 * (c * part J h ^ 2) * truncated J h i j) := by
    rw [← e2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun τ _ => by rw [Pi.neg_apply]; ring
  have e4 : ∑ τ, (r τ * (-difference J i j) τ) * agreement J h τ =
      -(2 * (c * part J k ^ 2) * truncated J k i j) := by
    rw [← e2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.neg_apply, ← hr]
    ring
  have e5 : ∑ τ, agreement J h τ = c * part J h ^ 2 := sum_agreement J h
  change (∑ τ, r τ * agreement J h τ) * _ ≤ _ * ∑ τ, (r τ * _) * _ at H
  simp only [Pi.neg_apply] at e3 e4
  rw [e1, e3, e4, e5] at H
  have hz : 0 < 2 * (c * part J h ^ 2) * (c * part J k ^ 2) :=
    mul_pos (mul_pos two_pos (mul_pos hc (pow_pos (part_pos J h) 2)))
      (mul_pos hc (pow_pos (part_pos J k) 2))
  refine le_of_mul_le_mul_left ?_ hz
  linarith only [H]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
