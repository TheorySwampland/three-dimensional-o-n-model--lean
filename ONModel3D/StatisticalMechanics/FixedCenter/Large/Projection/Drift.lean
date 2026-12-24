module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Band
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The adjoint of the hidden gradient under the exponential weight is the
uniform sum of its bands, center-kernel/projection.md, lines 80–100 and
176–190. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} {φ ψ : Poly I N}

/-- The adjoint of the rotations of the hidden axis into the visible axes,
applied to the visible gradient of `ψ`. -/
def drift (a b : Fin N) (S ψ : Poly I N) : Poly I N :=
  -∑ i, ∑ k ∈ outside a b, (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
    pderiv (i, k) ψ * rot a k (Pi.single i 1) S)

/-- The exponential weight. -/
def weight (S : Poly I N) : C(I → Spin N, ℝ) := ⟨fun σ => Real.exp (ev S σ), (continuous_ev S).rexp⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem weight_apply (S : Poly I N) (σ : I → Spin N) : weight S σ = Real.exp (ev S σ) := rfl

omit [Fintype I] [DecidableEq I] in
theorem hasSum_weight (S : Poly I N) :
    HasSum (fun D : ℕ => (D.factorial : ℝ)⁻¹ • evC S ^ D) (weight S) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (evC S)
  convert h using 1
  ext σ
  have h1 := (ContinuousMap.evalCLM ℝ σ).hasSum h
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ev S σ)
  rw [weight_apply, Real.exp_eq_exp_ℝ]
  refine h2.unique (h1.congr_fun fun D => ?_)
  simp

omit [Fintype I] [DecidableEq I] in
theorem hasSum_weight_shift (S : Poly I N) :
    HasSum (fun D : ℕ => ((D.factorial : ℝ)⁻¹ * D) • evC S ^ (D - 1)) (weight S) := by
  have h : HasSum (fun D : ℕ => (((D + 1).factorial : ℝ)⁻¹ * ((D + 1 : ℕ) : ℝ)) •
      evC S ^ (D + 1 - 1)) (weight S) := by
    refine (hasSum_weight S).congr_fun fun D => ?_
    have hf : (D.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.factorial_ne_zero
    have hd : ((D + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.succ_ne_zero
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hd, mul_one]
  have h' := (hasSum_nat_add_iff (f := fun D : ℕ => ((D.factorial : ℝ)⁻¹ * D) •
    evC S ^ (D - 1)) 1).mp h
  simpa using h'

theorem hasSum_drop (S ψ : Poly I N) :
    HasSum (fun D => evC (drop a b S D ψ)) (evC (drift a b S ψ) * weight S) := by
  have h (i : I) (k : Fin N) : HasSum (fun D : ℕ => (D.factorial : ℝ)⁻¹ •
      evC (rot a k (Pi.single i 1) (pderiv (i, k) ψ * S ^ D)))
      (evC (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) S) * weight S) := by
    have h1 := (hasSum_weight S).mul_left (evC (rot a k (Pi.single i 1) (pderiv (i, k) ψ)))
    have h2 := (hasSum_weight_shift S).mul_left
      (evC (pderiv (i, k) ψ * rot a k (Pi.single i 1) S))
    rw [map_add, add_mul]
    refine (h1.add h2).congr_fun fun D => ?_
    ext σ
    have hD : ev (D : Poly I N) σ = D := map_natCast _ D
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      ContinuousMap.pow_apply, evC_apply, ev_mul, ev_pow, hD]
    ring
  have hs := (hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := outside a b)
    fun k _ => h i k).neg
  rw [drift, map_neg, map_sum, neg_mul, Finset.sum_mul]
  simp only [map_sum, Finset.sum_mul]
  refine hs.congr_fun fun D => ?_
  rw [drop, map_neg, map_smul, map_sum, Finset.smul_sum]
  simp only [map_sum, Finset.smul_sum]

omit [DecidableEq I] in
theorem integrable_weight (S : Poly I N) {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    Integrable (fun σ => F σ * Real.exp (ev S σ)) (prior I N) :=
  (hF.mul (continuous_ev S).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [DecidableEq I] in
theorem integral_rot_weight {k : Fin N} (hk : a ≠ k) (r : I → ℝ) (S p : Poly I N) :
    ∫ σ, ev (rot a k r p + p * rot a k r S) σ * Real.exp (ev S σ) ∂prior I N = 0 := by
  have h := mean_rot hk r S p
  have hz := (LeeYang.partition_pos (continuous_ev S)).ne'
  rw [mean, mean, ← neg_div, div_left_inj₀ hz] at h
  simp only [ev_add, add_mul]
  rw [integral_add (integrable_weight S (continuous_ev _)) (integrable_weight S (continuous_ev _)),
    h]
  simp only [ev_mul]
  exact neg_add_cancel _

/-- The pairing with the drift is the gradient form. -/
theorem integral_drift (S : Poly I N) (hφ : φ ∈ visible I a b) (ψ : Poly I N) :
    ∫ σ, ev φ σ * ev (drift a b S ψ) σ * Real.exp (ev S σ) ∂prior I N =
      ∑ i, ∑ k ∈ outside a b, ∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ)) σ *
        Real.exp (ev S σ) ∂prior I N := by
  have h (i : I) (k : Fin N) (hk : k ∈ outside a b) :
      ∫ σ, ev (φ * (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) S)) σ * Real.exp (ev S σ) ∂prior I N =
      -∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ)) σ *
        Real.exp (ev S σ) ∂prior I N := by
    have ha := (mem_outside.mp hk).1.symm
    have h0 := integral_rot_weight ha (Pi.single i 1) S (φ * pderiv (i, k) ψ)
    rw [← sub_eq_zero, sub_neg_eq_add, ← h0, ← integral_add (integrable_weight S (continuous_ev _))
      (integrable_weight S (continuous_ev _))]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [Derivation.leibniz, rot_visible ha i (hφ i).1, smul_eq_mul, ev_add, ev_mul]
    ring
  have he (σ : I → Spin N) : ev φ σ * ev (drift a b S ψ) σ * Real.exp (ev S σ) =
      -∑ i, ∑ k ∈ outside a b, ev (φ * (rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) S)) σ * Real.exp (ev S σ) := by
    simp only [drift, ev_neg, ev_sum, ev_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [he, integral_neg]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_weight S (continuous_ev _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_weight S (continuous_ev _),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk => by rw [h i k hk, neg_neg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
