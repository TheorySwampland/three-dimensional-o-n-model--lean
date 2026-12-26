module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Band
import Mathlib.Tactic

/-! Bound and sum the homogeneous terms of the drift. The action
includes the linear external field and the visible gradient has unit multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open FixedCenter.Large.Sign (Steady integral_hidden_le)
open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_add ev_sub ev_mul ev_sum ev_C ev_X ev_pow
  ev_neg ev_smul continuous_ev read inner_read integrable_ev integral_abs_mul_le norm_read_rot_le evC
  evC_apply rot_visible visible_pderiv hasSum_weight hasSum_weight_shift
  integral_rot_weight integral_ev_sum integral_ev_smul)
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {φ ψ S : Poly I N}
  {s : ℝ}

/-- The constants of the bands. -/
def bandCost (I : Type) [Fintype I] (N : ℕ+) (s : ℝ) (D : ℕ) : ℝ :=
  Fintype.card I * N * ((D + 1) * s ^ D / D.factorial)

omit [DecidableEq I] in
theorem bandCost_nonneg (hs : 0 ≤ s) (D : ℕ) : 0 ≤ bandCost I N s D := by
  unfold bandCost
  positivity

theorem abs_band_le (hS : Steady a S s) (D : ℕ) {n m : ℕ} (hφ : φ ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) (hn : φ.totalDegree ≤ n) (hm : ψ.totalDegree ≤ m) :
    |band a S D φ ψ| ≤ bandCost I N s D * (n * m) * (‖read φ‖ * ‖read ψ‖) := by
  have h0 : 0 ≤ s := zero_le_one.trans hS.one_le
  let Q : ℝ := (n * m) * (‖read φ‖ * ‖read ψ‖)
  have hQ : 0 ≤ Q := by positivity
  let K : ℝ := ((D + 1) * s ^ D * Q)
  have hK : 0 ≤ K := by positivity
  have ht (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      |∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ) * S ^ D) σ
        ∂prior I N| ≤ K := by
    let U := pderiv (i, k) φ * pderiv (i, k) ψ
    have hU : U ∈ visible I a a := mul_mem (visible_pderiv hφ _) (visible_pderiv hψ _)
    refine (abs_single_le hS D i hU).trans ?_
    exact mul_le_mul_of_nonneg_left (integral_hidden_le (mem_outside.mp hk).1 i hφ hψ hn hm)
      (by positivity)
  have hf : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
  rw [band, abs_mul, abs_of_nonneg (inv_nonneg.mpr hf.le)]
  have hsum : |∑ i, ∑ k ∈ outside a a, ∫ σ, ev (X (i, a) * (pderiv (i, k) φ *
      pderiv (i, k) ψ) * S ^ D) σ ∂prior I N| ≤ Fintype.card I * (N * K) := by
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
    Summable fun D => bandCost I N s D * (1 + ((D * d : ℕ) : ℝ)) ^ 5 := by
  simpa [bandCost, FixedCenter.Large.Sign.bandCost, mul_comm] using
    (FixedCenter.Large.Sign.summable_bandCost (N := N) (I := Unit)
      (c := fun _ => (Fintype.card I : ℝ)) hs d)

/-- The adjoint of the weighted rotations applied to the visible gradient. -/
def drift (a : Fin N) (S ψ : Poly I N) : Poly I N :=
  -∑ i, ∑ k ∈ outside a a, (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
    pderiv (i, k) ψ * rot a k (Pi.single i 1) S)

theorem hasSum_drop (S ψ : Poly I N) :
    HasSum (fun D => evC (drop a S D ψ)) (evC (drift a S ψ) * Projection.weight S) := by
  have h (i : I) (k : Fin N) : HasSum (fun D : ℕ => (D.factorial : ℝ)⁻¹ •
      evC (rot a k (Pi.single i 1) (pderiv (i, k) ψ * S ^ D)))
      (evC (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) S) * Projection.weight S) := by
    generalize pderiv (i, k) ψ = p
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
    ∫ σ, ev φ σ * ev (drift a S ψ) σ * Real.exp (ev S σ) ∂prior I N =
      ∑ i, ∑ k ∈ outside a a, ∫ σ, ev (X (i, a) * (pderiv (i, k) φ *
        pderiv (i, k) ψ)) σ * Real.exp (ev S σ) ∂prior I N := by
  have h (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      ∫ σ, ev (φ * (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) S)) σ * Real.exp (ev S σ)
          ∂prior I N =
      -∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ)) σ *
        Real.exp (ev S σ) ∂prior I N := by
    have ha := (mem_outside.mp hk).1.symm
    let p := pderiv (i, k) ψ
    have h0 := integral_rot_weight ha (Pi.single i 1) S (φ * p)
    rw [← sub_eq_zero, sub_neg_eq_add, ← h0, ← integral_add (Projection.integrable_weight S (continuous_ev _))
      (Projection.integrable_weight S (continuous_ev _))]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [Derivation.leibniz, rot_visible ha i (hφ i).1, smul_eq_mul, ev_add, ev_mul, p]
    ring
  have he (σ : I → Spin N) : ev φ σ * ev (drift a S ψ) σ * Real.exp (ev S σ) =
      -∑ i, ∑ k ∈ outside a a, ev (φ * (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) S)) σ * Real.exp (ev S σ) := by
    simp only [drift, ev_neg, ev_sum, ev_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [he, integral_neg]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    Projection.integrable_weight S (continuous_ev _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => Projection.integrable_weight S (continuous_ev _),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk => by rw [h i k hk, neg_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
