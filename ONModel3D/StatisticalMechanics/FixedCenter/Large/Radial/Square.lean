module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Parts

/-! The square identity for the drift of a vector field in the lengths,
uniform-phase-diagram/arm/radial.md, lines 56–88. It holds for every field
whose components vanish at the largest length together with their
derivatives in the other lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {R : ℝ}

omit [Fintype P] [DecidableEq P] in
theorem Closed.mul {p : P} {φ : MvPolynomial P ℝ} (h : Closed R p φ) (ψ : MvPolynomial P ℝ) :
    Closed R p (φ * ψ) := fun t ht => by rw [map_mul, ContinuousMap.mul_apply, h t ht, zero_mul]

namespace Frame

variable (M : Frame I E P)

/-- The divergence of a field at one site against the Gaussian law. -/
def gap (W : P → MvPolynomial P ℝ) (p : P) : MvPolynomial P ℝ := pderiv p (W p) - W p

/-- The field term. -/
def supply (W : P → MvPolynomial P ℝ) : MvPolynomial P ℝ := C M.pull * ∑ p, W p

/-- The sum over the sites of the reduced divergence times a reading of the sites. -/
def collect (W : P → MvPolynomial P ℝ) (F : I ⊕ P → C(P → ℝ, ℝ)) : C(P → ℝ, ℝ) :=
  ∑ p, (val (gap W p) * F (Sum.inr p) +
    M.strength p • (val (W p) * (F (Sum.inl (M.left p)) + F (Sum.inl (M.right p)))))

variable {M} {W : P → MvPolynomial P ℝ}

theorem gauss_drift (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (hW : ∀ p, Closed R p (W p)) (a : Fin N)
    (A : MvPolynomial P ℝ) :
    gauss (N - 1) R (val A * (val (M.supply W) * M.moment a 1 + M.collect W (M.mag a))) =
      -∑ p, gauss (N - 1) R (val (W p * pderiv p A) * M.mag a (Sum.inr p)) := by
  have h := Finset.sum_eq_zero fun p (_ : p ∈ Finset.univ) =>
    M.gauss_first hN hR a p ((hW p).mul A)
  rw [← map_sum] at h
  rw [← map_sum, eq_neg_iff_add_eq_zero, ← map_add, ← h]
  refine congrArg _ ?_
  simp only [collect, supply, gap, Finset.mul_sum, map_mul, map_sum, map_sub, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext t
  have hc : val (C M.pull : MvPolynomial P ℝ) t = M.pull := by rw [val_apply, eval_C]
  simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, hc]
  ring

theorem gauss_drift_second (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (hab : a ≠ b)
    (hW : ∀ p, Closed R p (W p)) (A : MvPolynomial P ℝ) (j : I ⊕ P) :
    gauss (N - 1) R (val A * (val (M.supply W) * M.mag a j + M.collect W fun i => M.dif a b i j)) =
      -∑ p, gauss (N - 1) R (val (W p * pderiv p A) * M.dif a b (Sum.inr p) j) := by
  have h := Finset.sum_eq_zero fun p (_ : p ∈ Finset.univ) =>
    M.gauss_second hN hR hab p j ((hW p).mul A)
  rw [← map_sum] at h
  rw [← map_sum, eq_neg_iff_add_eq_zero, ← map_add, ← h]
  refine congrArg _ ?_
  simp only [collect, supply, gap, Finset.mul_sum, map_mul, map_sum, map_sub, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext t
  have hc : val (C M.pull : MvPolynomial P ℝ) t = M.pull := by rw [val_apply, eval_C]
  simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, hc]
  ring

variable (M W) in
/-- The square of the drift before the average over the unit spins. -/
def square (a b : Fin N) : C(P → ℝ, ℝ) :=
  val (M.supply W) ^ 2 * M.moment a 1 + 2 * val (M.supply W) * M.collect W (M.mag a) +
    M.collect W fun j => M.collect W fun i => M.dif a b i j

omit [DecidableEq I] [DecidableEq P] in
theorem square_eq (a b : Fin N) : M.square W a b =
    val (M.supply W) * (val (M.supply W) * M.moment a 1 + M.collect W (M.mag a)) +
      ∑ k, (val (gap W k) * (val (M.supply W) * M.mag a (Sum.inr k) +
          M.collect W fun i => M.dif a b i (Sum.inr k)) +
        M.strength k • (val (W k) * (val (M.supply W) * M.mag a (Sum.inl (M.left k)) +
            M.collect W fun i => M.dif a b i (Sum.inl (M.left k))) +
          val (W k) * (val (M.supply W) * M.mag a (Sum.inl (M.right k)) +
            M.collect W fun i => M.dif a b i (Sum.inl (M.right k))))) := by
  have h : ∑ k, (val (gap W k) * (val (M.supply W) * M.mag a (Sum.inr k) +
          M.collect W fun i => M.dif a b i (Sum.inr k)) +
        M.strength k • (val (W k) * (val (M.supply W) * M.mag a (Sum.inl (M.left k)) +
            M.collect W fun i => M.dif a b i (Sum.inl (M.left k))) +
          val (W k) * (val (M.supply W) * M.mag a (Sum.inl (M.right k)) +
            M.collect W fun i => M.dif a b i (Sum.inl (M.right k))))) =
      val (M.supply W) * M.collect W (M.mag a) +
        M.collect W fun j => M.collect W fun i => M.dif a b i j := by
    rw [collect.eq_1 M W (M.mag a), collect.eq_1 M W fun j => M.collect W fun i => M.dif a b i j,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_add, mul_add, mul_smul_comm]
    ring_nf
  rw [h, square]
  ring

/-- The square of the drift is a sum of products of first derivatives of the field. -/
theorem gauss_square_eq (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (hab : a ≠ b)
    (hW : ∀ p, Closed R p (W p)) (hD : ∀ p q, p ≠ q → Closed R p (pderiv q (W p))) :
    gauss (N - 1) R (M.square W a b) = ∑ i, ∑ k, gauss (N - 1) R
      (val (pderiv k (W i) * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inr k)) := by
  have hc (i k : P) := M.gauss_second (a := a) (b := b) hN hR hab k (Sum.inr i)
    (φ := W i * pderiv i (W k)) (by
      by_cases h : k = i
      · subst h
        exact (hW k).mul _
      · rw [mul_comm]
        exact (hD k i h).mul _)
  have hq := M.gauss_drift hN hR hW a (M.supply W)
  have hg (k : P) := gauss_drift_second (M := M) hN hR hab hW (gap W k) (Sum.inr k)
  have hl (k : P) := gauss_drift_second (M := M) hN hR hab hW (W k) (Sum.inl (M.left k))
  have hr (k : P) := gauss_drift_second (M := M) hN hR hab hW (W k) (Sum.inl (M.right k))
  let Λ := gauss (P := P) (N - 1) R
  let x (i k : P) := Λ (val (W i * pderiv i (W k)) * M.mag a (Sum.inr i))
  let y (i k : P) := Λ (val (W i * pderiv i (gap W k)) * M.dif a b (Sum.inr i) (Sum.inr k))
  let z (i k : P) := Λ (val (W i * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inl (M.left k)))
  let w (i k : P) := Λ (val (W i * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inl (M.right k)))
  have hx (i : P) : Λ (val (W i * pderiv i (M.supply W)) * M.mag a (Sum.inr i)) =
      ∑ k, M.pull * x i k := by
    rw [← Finset.mul_sum, ← map_sum]
    refine Eq.trans (congrArg _ ?_) (Λ.map_smul M.pull (∑ k, val (W i * pderiv i (W k)) *
      M.mag a (Sum.inr i)))
    rw [supply, pderiv_C_mul, map_sum, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext t
    have hv : val (C M.pull : MvPolynomial P ℝ) t = M.pull := by rw [val_apply, eval_C]
    simp only [map_mul, ContinuousMap.mul_apply, ContinuousMap.smul_apply, hv, smul_eq_mul]
    ring
  have ht (i k : P) : Λ (val (pderiv k (W i) * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inr k)) =
      -(M.pull * x i k) - y i k - M.strength k * (z i k + w i k) := by
    have h := hc i k
    have he : val (pderiv k (W i * pderiv i (W k))) * M.dif a b (Sum.inr k) (Sum.inr i) +
        val (W i * pderiv i (W k)) * (M.strength k • (M.dif a b (Sum.inl (M.left k)) (Sum.inr i) +
          M.dif a b (Sum.inl (M.right k)) (Sum.inr i)) + M.pull • M.mag a (Sum.inr i) -
            M.dif a b (Sum.inr k) (Sum.inr i)) =
        val (pderiv k (W i) * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inr k) +
          M.pull • (val (W i * pderiv i (W k)) * M.mag a (Sum.inr i)) +
          val (W i * pderiv i (gap W k)) * M.dif a b (Sum.inr i) (Sum.inr k) +
          M.strength k • (val (W i * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inl (M.left k)) +
            val (W i * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inl (M.right k))) := by
      rw [M.dif_comm a b (Sum.inr k) (Sum.inr i), M.dif_comm a b (Sum.inl (M.left k)),
        M.dif_comm a b (Sum.inl (M.right k)), gap,
        show pderiv i (pderiv k (W k) - W k) = pderiv i (pderiv k (W k)) - pderiv i (W k) from
          map_sub _ _ _, pderiv_comm i k (W k),
        Derivation.leibniz]
      ext t
      simp only [map_add, map_sub, map_mul, smul_eq_mul, ContinuousMap.add_apply,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply]
      ring
    rw [he] at h
    simp only [map_add, LinearMap.map_smul, smul_eq_mul] at h
    simp only [Λ, x, y, z, w]
    linarith only [h]
  rw [square_eq, map_add, map_sum, hq]
  simp only [map_add, LinearMap.map_smul, hg, hl, hr, smul_eq_mul]
  change -∑ i, Λ (val (W i * pderiv i (M.supply W)) * M.mag a (Sum.inr i)) +
    ∑ k, (-∑ i, y i k + M.strength k * (-∑ i, z i k + -∑ i, w i k)) = ∑ i, ∑ k,
      Λ (val (pderiv k (W i) * pderiv i (W k)) * M.dif a b (Sum.inr i) (Sum.inr k))
  simp only [hx, ht]
  have hs : ∑ k, (-∑ i, y i k + M.strength k * (-∑ i, z i k + -∑ i, w i k)) =
      ∑ i, ∑ k, (-y i k - M.strength k * (z i k + w i k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [hs, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring


end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
