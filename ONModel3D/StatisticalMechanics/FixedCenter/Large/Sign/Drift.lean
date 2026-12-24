module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Band
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Ring.Pow

/-! The bands of the weighted form decay faster than any power of their width and
sum to the drift, center-kernel/projection.md, lines 176–196, in the variant of
uniform-phase-diagram/center/sign.md, lines 112–121. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_add ev_sub ev_mul ev_sum ev_C ev_X ev_pow
  ev_neg ev_smul continuous_ev read inner_read integrable_ev integral_abs_mul_le norm_read_rot_le evC
  evC_apply rot_visible visible_pderiv hasSum_weight hasSum_weight_shift
  integral_rot_weight integral_ev_sum integral_ev_smul)
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {φ ψ S : Poly I N}
  {c : I → ℝ} {s : ℝ}

/-- The squared hidden coordinate controls the visible derivatives. -/
theorem integral_hidden_le {k : Fin N} {n m : ℕ} (hk : k ≠ a) (i : I)
    (hφ : φ ∈ visible I a a) (hψ : ψ ∈ visible I a a)
    (hn : φ.totalDegree ≤ n) (hm : ψ.totalDegree ≤ m) :
    ∫ σ, (σ i).val a ^ 2 * |ev (pderiv (i, k) φ * pderiv (i, k) ψ) σ| ∂prior I N ≤
      (n * m) * (‖read φ‖ * ‖read ψ‖) := by
  refine le_trans (le_of_eq ?_) ((integral_abs_mul_le (evC (rot a k (Pi.single i 1) φ))
    (evC (rot a k (Pi.single i 1) ψ))).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [evC_apply, rot_visible hk.symm i (hφ i).1, rot_visible hk.symm i (hψ i).1, ev_mul,
      ev_X, abs_mul]
    rw [← sq_abs ((σ i).val a)]
    ring
  · exact (mul_le_mul (norm_read_rot_le hk.symm i hn) (norm_read_rot_le hk.symm i hm)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The constants of the bands. -/
def bandCost (I : Type) [Fintype I] (N : ℕ+) (c : I → ℝ) (s : ℝ) (D : ℕ) : ℝ :=
  Fintype.card I * N * (∑ j, |c j|) * ((D + 1) * s ^ D / D.factorial)

omit [DecidableEq I] in
theorem bandCost_nonneg (hs : 0 ≤ s) (D : ℕ) : 0 ≤ bandCost I N c s D := by
  unfold bandCost
  positivity

theorem abs_band_le (hS : Steady a S s) (D : ℕ) {n m : ℕ} (hφ : φ ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) (hn : φ.totalDegree ≤ n) (hm : ψ.totalDegree ≤ m) :
    |band a c S D φ ψ| ≤ bandCost I N c s D * (n * m) * (‖read φ‖ * ‖read ψ‖) := by
  have h0 : 0 ≤ s := zero_le_one.trans hS.one_le
  let Q : ℝ := (n * m) * (‖read φ‖ * ‖read ψ‖)
  have hQ : 0 ≤ Q := by positivity
  let K : ℝ := (∑ j, |c j|) * ((D + 1) * s ^ D * Q)
  have hK : 0 ≤ K := by positivity
  have ht (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      |∫ σ, ev (X (i, a) * (loadPoly a c * (pderiv (i, k) φ * pderiv (i, k) ψ)) * S ^ D) σ
        ∂prior I N| ≤ K := by
    let U := pderiv (i, k) φ * pderiv (i, k) ψ
    have hU : U ∈ visible I a a := mul_mem (visible_pderiv hφ _) (visible_pderiv hψ _)
    have e : X (i, a) * (loadPoly a c * U) * S ^ D =
        ∑ j, c j • (X (i, a) * (X (j, a) * U) * S ^ D) := by
      rw [loadPoly, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_C_mul]; ring
    change |∫ σ, ev (X (i, a) * (loadPoly a c * U) * S ^ D) σ ∂prior I N| ≤ K
    rw [e, integral_ev_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show K = ∑ j, |c j| * ((D + 1) * s ^ D * Q) from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_ev_smul, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_pair_le hS D i j hU).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (integral_hidden_le (mem_outside.mp hk).1 i hφ hψ hn hm)
      (by positivity)
  have hf : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
  rw [band, abs_mul, abs_of_nonneg (inv_nonneg.mpr hf.le)]
  have hsum : |∑ i, ∑ k ∈ outside a a, ∫ σ, ev (X (i, a) * (loadPoly a c * (pderiv (i, k) φ *
      pderiv (i, k) ψ)) * S ^ D) σ ∂prior I N| ≤ Fintype.card I * (N * K) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      ((N : ℝ) * K) fun i _ => ?_).trans_eq (by simp))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (ht i)).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK
    have := Finset.card_le_univ (outside a a)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hf.le)).trans_eq ?_
  unfold bandCost K Q
  field_simp

omit [DecidableEq I] in
theorem summable_bandCost (hs : 0 ≤ s) (d : ℕ) :
    Summable fun D => bandCost I N c s D * (1 + ((D * d : ℕ) : ℝ)) ^ 5 := by
  let x : ℝ := 2 * s * (1 + d) ^ 5
  have h := (Real.summable_pow_div_factorial x).mul_left
    (Fintype.card I * N * (∑ j, |c j|) : ℝ)
  refine h.of_nonneg_of_le (fun D => mul_nonneg (bandCost_nonneg hs D) (by positivity))
    fun D => ?_
  have h1 : (1 + ((D * d : ℕ) : ℝ)) ^ 5 ≤ ((1 + (d : ℝ)) ^ 5) ^ D := by
    rw [← pow_mul, mul_comm 5 D, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    rw [Nat.cast_mul]
    exact one_add_mul_le_pow (by linarith only [Nat.cast_nonneg (α := ℝ) d]) D
  have h2 : (D : ℝ) + 1 ≤ 2 ^ D := by exact_mod_cast D.lt_two_pow_self
  have hf : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
  unfold bandCost x
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hf.le
  rw [mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (pow_nonneg hs _)) h1 (by positivity)
    (by positivity)

/-- The adjoint of the weighted rotations applied to the visible gradient. -/
def drift (a : Fin N) (c : I → ℝ) (S ψ : Poly I N) : Poly I N :=
  -∑ i, ∑ k ∈ outside a a, (rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ) +
    loadPoly a c * pderiv (i, k) ψ * rot a k (Pi.single i 1) S)

theorem hasSum_drop (S ψ : Poly I N) :
    HasSum (fun D => evC (drop a c S D ψ)) (evC (drift a c S ψ) * Projection.weight S) := by
  have h (i : I) (k : Fin N) : HasSum (fun D : ℕ => (D.factorial : ℝ)⁻¹ •
      evC (rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ * S ^ D)))
      (evC (rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ) +
        loadPoly a c * pderiv (i, k) ψ * rot a k (Pi.single i 1) S) * Projection.weight S) := by
    generalize loadPoly a c * pderiv (i, k) ψ = p
    have h1 := (hasSum_weight S).mul_left (evC (rot a k (Pi.single i 1) p))
    have h2 := (hasSum_weight_shift S).mul_left (evC (p * rot a k (Pi.single i 1) S))
    rw [map_add, add_mul]
    refine (h1.add h2).congr_fun fun D => ?_
    ext σ
    have hD : ev (D : Poly I N) σ = D := map_natCast _ D
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      ContinuousMap.pow_apply, evC_apply, ev_mul, ev_pow, hD]
    ring
  have hs := (hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := outside a a)
    fun k _ => h i k).neg
  rw [drift, map_neg, map_sum, neg_mul, Finset.sum_mul]
  simp only [map_sum, Finset.sum_mul]
  refine hs.congr_fun fun D => ?_
  rw [drop, map_neg, map_smul, map_sum, Finset.smul_sum]
  simp only [map_sum, Finset.smul_sum]

/-- The pairing with the drift is the gradient form. -/
theorem integral_drift (S : Poly I N) (hφ : φ ∈ visible I a a) (ψ : Poly I N) :
    ∫ σ, ev φ σ * ev (drift a c S ψ) σ * Real.exp (ev S σ) ∂prior I N =
      ∑ i, ∑ k ∈ outside a a, ∫ σ, ev (X (i, a) * (loadPoly a c * (pderiv (i, k) φ *
        pderiv (i, k) ψ))) σ * Real.exp (ev S σ) ∂prior I N := by
  have h (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      ∫ σ, ev (φ * (rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ) +
        loadPoly a c * pderiv (i, k) ψ * rot a k (Pi.single i 1) S)) σ * Real.exp (ev S σ)
          ∂prior I N =
      -∫ σ, ev (X (i, a) * (loadPoly a c * (pderiv (i, k) φ * pderiv (i, k) ψ))) σ *
        Real.exp (ev S σ) ∂prior I N := by
    have ha := (mem_outside.mp hk).1.symm
    generalize hp : loadPoly a c * pderiv (i, k) ψ = p
    have h0 := integral_rot_weight ha (Pi.single i 1) S (φ * p)
    rw [← sub_eq_zero, sub_neg_eq_add, ← h0, ← integral_add (Projection.integrable_weight S (continuous_ev _))
      (Projection.integrable_weight S (continuous_ev _))]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have e : ev p σ = ev (loadPoly a c) σ * ev (pderiv (i, k) ψ) σ := by rw [← hp, ev_mul]
    simp only [Derivation.leibniz, rot_visible ha i (hφ i).1, smul_eq_mul, ev_add, ev_mul, e]
    ring
  have he (σ : I → Spin N) : ev φ σ * ev (drift a c S ψ) σ * Real.exp (ev S σ) =
      -∑ i, ∑ k ∈ outside a a, ev (φ * (rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ) +
        loadPoly a c * pderiv (i, k) ψ * rot a k (Pi.single i 1) S)) σ * Real.exp (ev S σ) := by
    simp only [drift, ev_neg, ev_sum, ev_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [he, integral_neg]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    Projection.integrable_weight S (continuous_ev _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => Projection.integrable_weight S (continuous_ev _),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk => by rw [h i k hk, neg_neg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
