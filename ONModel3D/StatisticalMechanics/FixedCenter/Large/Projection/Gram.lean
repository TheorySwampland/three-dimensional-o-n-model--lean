module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Moment
import Mathlib.Analysis.InnerProductSpace.Positive

/-! A potential with small second derivative costs a fraction of the field
term, center/transport.md, (2) and the following paragraph. Both Gram
matrices have diagonal at most the squared conditional magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MvPolynomial LeeYang PhaseDiagram
open Plane (magnet split)

/-- A bilinear form bounded in the Euclidean norm, contracted with the
difference of two Gram matrices. -/
theorem gram_le {I K : Type*} [Fintype I] {s : Finset K} {M : I → I → ℝ} {m : I → ℝ}
    {T : I → I → K → K → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hs : ∀ i j, M i j = M j i)
    (hM : ∀ x : I → ℝ, ∑ i, ∑ j, x i * x j * M i j ≤ (∑ i, x i * m i) ^ 2)
    (hM0 : ∀ i, 0 ≤ M i i)
    (hT : ∀ w : I → K → ℝ, |∑ i, ∑ j, ∑ k ∈ s, ∑ l ∈ s, w i k * w j l * T i j k l| ≤
      κ * ∑ i, ∑ k ∈ s, w i k ^ 2) (w : I → K → ℝ) :
    ∑ i, ∑ j, M i j * ∑ k ∈ s, ∑ l ∈ s, w i k * w j l * T i j k l ≤
      2 * κ * ∑ i, m i ^ 2 * ∑ k ∈ s, w i k ^ 2 := by
  classical
  let D : Matrix I I ℝ := fun i j => m i * m j - M i j
  have hD : D.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext i j
      change star (m j * m i - M j i) = m i * m j - M i j
      rw [star_trivial, hs j i, mul_comm (m j)]
    · have h := hM x
      have he : star x ⬝ᵥ D.mulVec x = (∑ i, x i * m i) ^ 2 - ∑ i, ∑ j, x i * x j * M i j := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        simp only [dotProduct, Matrix.mulVec, star_trivial, D, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [he]
      exact sub_nonneg.mpr h
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hD
  have hv' (i j : I) : m i * m j - M i j = ∑ r, v r i * v r j := by
    have := congrFun (congrFun hv i) j
    simpa [D, Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  let t (i j : I) := ∑ k ∈ s, ∑ l ∈ s, w i k * w j l * T i j k l
  let c (i : I) := ∑ k ∈ s, w i k ^ 2
  have hx (x : I → ℝ) : |∑ i, ∑ j, x i * x j * t i j| ≤ κ * ∑ i, x i ^ 2 * c i := by
    have h := hT fun i k => x i * w i k
    have e1 : ∑ i, ∑ j, ∑ k ∈ s, ∑ l ∈ s, x i * w i k * (x j * w j l) * T i j k l =
        ∑ i, ∑ j, x i * x j * t i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ i, ∑ k ∈ s, (x i * w i k) ^ 2 = ∑ i, x i ^ 2 * c i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rwa [e1, e2] at h
  have hc (i : I) : 0 ≤ c i := Finset.sum_nonneg fun k _ => sq_nonneg _
  have he : ∑ i, ∑ j, M i j * t i j = ∑ i, ∑ j, m i * m j * t i j -
      ∑ r, ∑ i, ∑ j, v r i * v r j * t i j := by
    have h1 : ∑ r, ∑ i, ∑ j, v r i * v r j * t i j =
        ∑ i, ∑ j, (∑ r, v r i * v r j) * t i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hv']
    ring
  have hr : ∑ r, ∑ i, v r i ^ 2 * c i ≤ ∑ i, m i ^ 2 * c i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hc i)
    have := hv' i i
    simp only [← sq] at this
    rw [← this]
    linarith only [hM0 i]
  have h1 := (abs_le.mp (hx m)).2
  have h2 : -(κ * ∑ i, m i ^ 2 * c i) ≤ ∑ r, ∑ i, ∑ j, v r i * v r j * t i j := by
    have h3 : ∑ r, -(κ * ∑ i, v r i ^ 2 * c i) ≤ ∑ r, ∑ i, ∑ j, v r i * v r j * t i j :=
      Finset.sum_le_sum fun r _ => (abs_le.mp (hx (v r))).1
    refine le_trans ?_ h3
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hr hκ
  change ∑ i, ∑ j, M i j * t i j ≤ 2 * κ * ∑ i, m i ^ 2 * c i
  rw [he]
  linarith only [h1, h2]

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B ψ : Poly I N}

/-- The second derivative of the potential in the visible directions. -/
def Curved (a b : Fin N) (B : Poly I N) (κ : ℝ) : Prop :=
  ∀ (σ : I → Spin N) (w : I → Fin N → ℝ),
    |∑ i, ∑ j, ∑ k ∈ outside a b, ∑ l ∈ outside a b,
      w i k * w j l * ev (pderiv (i, k) (pderiv (j, l) B)) σ| ≤
        κ * ∑ i, ∑ k ∈ outside a b, w i k ^ 2

theorem magnet_le_one (σ : I → Spin N) (i : I) : magnet a b u v J h σ i ≤ 1 := by
  have hb : Plane.bracket a b u v J h σ (fun x => XY.re (x i)) ≤ 1 := by
    rw [Plane.bracket_eq_mean]
    refine LayerBridge.Capacity.mean_le (Plane.continuous_rotorAction u v _ _)
      ((Plane.continuous_re i).comp (XY.points I).continuous) fun η => ?_
    exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  refine (mul_le_mul_of_nonneg_left hb (Plane.radius_nonneg _)).trans ?_
  rw [mul_one]
  exact Plane.radius_le_one _

/-- The pointwise lower bound for the conditioned remainder. -/
theorem rest_ge (hab : a ≠ b) (hB : B ∈ visible I a b) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {κ : ℝ} (hκ : 0 ≤ κ) (hc : Curved a b B κ) (σ : I → Spin N) :
    ∑ i, magnet a b u v J h σ i * ((h i - 2 * κ) * ∑ k ∈ outside a b, ev (pderiv (i, k) ψ) σ ^ 2) +
      ∑ i, ∑ j, split a b u v J h σ i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
        ev (pderiv (i, k) (pderiv (j, l) ψ)) σ ^ 2 ≤ rest hab u v J h B ψ σ := by
  let m := magnet a b u v J h σ
  let M := split a b u v J h σ
  let w (i : I) (k : Fin N) := ev (pderiv (i, k) ψ) σ
  have hg := gram_le (s := outside a b) (M := M) (m := m) hκ (Plane.split_comm σ)
    (Plane.split_sum_le hJ hh σ) (fun i => Plane.split_nonneg hJ hh σ i i) (hc σ) w
  have hm1 (i : I) : m i ^ 2 ≤ m i := by
    have h0 : 0 ≤ m i := Plane.magnet_nonneg hJ hh σ i
    have h1 : m i ≤ 1 := magnet_le_one σ i
    nlinarith only [h0, h1]
  have hr : rest hab u v J h B ψ σ =
      ∑ i, m i * (h i * ∑ k ∈ outside a b, w i k ^ 2) +
        ∑ i, ∑ j, M i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
          ev (pderiv (i, k) (pderiv (j, l) ψ)) σ ^ 2 +
        ∑ e, M (u e) (v e) * (J e * ∑ k ∈ outside a b, (w (u e) k - w (v e) k) ^ 2) -
        ∑ i, ∑ j, M i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
          w i k * w j l * ev (pderiv (i, k) (pderiv (j, l) B)) σ := by
    dsimp only [rest]
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.sum_apply,
      ContinuousMap.mul_apply, evC_apply, ev_mul, ev_sum, ev_pow, ev_sub, ev_C,
      condition_first hab hB, condition_pairing hab hB, Finset.mul_sum, m, M, w]
  have he : 0 ≤ ∑ e, M (u e) (v e) * (J e * ∑ k ∈ outside a b, (w (u e) k - w (v e) k) ^ 2) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (Plane.split_nonneg hJ hh σ _ _)
      (mul_nonneg (hJ e) (Finset.sum_nonneg fun k _ => sq_nonneg _))
  have hs : 2 * κ * ∑ i, m i ^ 2 * ∑ k ∈ outside a b, w i k ^ 2 ≤
      ∑ i, m i * (2 * κ * ∑ k ∈ outside a b, w i k ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 0 ≤ 2 * κ * ∑ k ∈ outside a b, w i k ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right (hm1 i) h1]
  have hd : ∑ i, m i * ((h i - 2 * κ) * ∑ k ∈ outside a b, w i k ^ 2) =
      ∑ i, m i * (h i * ∑ k ∈ outside a b, w i k ^ 2) -
        ∑ i, m i * (2 * κ * ∑ k ∈ outside a b, w i k ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hr]
  change ∑ i, m i * ((h i - 2 * κ) * ∑ k ∈ outside a b, w i k ^ 2) + _ ≤ _
  rw [hd]
  linarith only [hg, he, hs]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
