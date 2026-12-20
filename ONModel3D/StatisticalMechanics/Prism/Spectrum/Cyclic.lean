module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Hankel
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Bound
public import NonzeroQFT.HankelSpectrum
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cyclic transfer moments in prism/layer.md, lines 43–59, and
prism/sampling.md, lines 18–30. The spectral variable represents the
transfer divided by its positive scale, so a single transfer contributes
one scale factor in the energy identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def spectral : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ((A.hankel_scaled A.scale_pos).exists_hausdorff_measure ⟨_, A.bounded_scaled⟩).choose

theorem spectral_moment (n : ℕ) :
    (∫ t, (t : ℝ)^n ∂A.spectral.toMeasure) = A.partition n / A.scale^n :=
  ((A.hankel_scaled A.scale_pos).exists_hausdorff_measure ⟨_, A.bounded_scaled⟩).choose_spec n

def cyclic : Polynomial ℝ →ₗ[ℝ] C(X,ℝ) :=
  (Polynomial.basisMonomials ℝ).constr ℝ fun i => (A.scale^i)⁻¹ • A.state i

theorem cyclic_X_pow (i : ℕ) :
    A.cyclic (Polynomial.X ^ i) = (A.scale^i)⁻¹ • A.state i := by
  rw [Polynomial.X_pow_eq_monomial]
  exact (Polynomial.basisMonomials ℝ).constr_basis ℝ (fun j => (A.scale^j)⁻¹ • A.state j) i

theorem cyclic_apply (p : Polynomial ℝ) :
    A.cyclic p = ∑ i ∈ p.support, (p.coeff i / A.scale^i) • A.state i := by
  refine (congrArg A.cyclic p.as_sum_support_C_mul_X_pow).trans ?_
  simp only [map_sum, ← Polynomial.smul_eq_C_mul, map_smul, cyclic_X_pow, smul_smul,
    div_eq_mul_inv]

private theorem eval_pair (p q : Polynomial ℝ) (t : ℝ) :
    t * (p.eval t * q.eval t) = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (p.coeff i * q.coeff j) * t^(i+(j+1)) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_succ]
  ring

theorem cyclic_pairing (p q : Polynomial ℝ) :
    A.pairing (A.cyclic p) (A.evolve (A.cyclic q)) =
      A.scale * ∫ t, (t : ℝ) * (p.eval (t : ℝ) * q.eval (t : ℝ)) ∂A.spectral.toMeasure := by
  let F (i j : ℕ) (t : Set.Icc (0 : ℝ) 1) :=
    (p.coeff i * q.coeff j) * (t : ℝ)^(i+(j+1))
  have hi (i j : ℕ) : Integrable (F i j) A.spectral.toMeasure := by
    have hc : Continuous (F i j) := continuous_const.mul (continuous_subtypeVal.pow _)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (t : Set.Icc (0 : ℝ) 1) : (t : ℝ) * (p.eval (t : ℝ) * q.eval (t : ℝ)) =
      ∑ i ∈ p.support, ∑ j ∈ q.support, F i j t := eval_pair p q t
  rw [cyclic_apply, cyclic_apply, evolve_sum, pairing_sum_left]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_sum_right, Finset.mul_sum, integral_finsetSum _ (fun j _ => hi i j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  rw [← state_succ, state_pairing, integral_const_mul, spectral_moment, pow_add, pow_succ]
  have hp := A.scale_pos
  field_simp

theorem cyclic_energy (p : Polynomial ℝ) :
    A.pairing (A.cyclic p) (A.evolve (A.cyclic p)) =
      A.scale * ∫ t, (t : ℝ) * (p.eval (t : ℝ))^2 ∂A.spectral.toMeasure := by
  simpa only [sq] using A.cyclic_pairing p p

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
end
