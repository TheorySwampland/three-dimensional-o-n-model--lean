module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Definition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-! Integration by parts for a single Gaussian coordinate, allowing
values in the algebra of operators on a complex carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0}

theorem pdf_deriv (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(v:ℝ)⁻¹ * x * gaussianPDFReal 0 v x) x := by
  have h := (((((hasDerivAt_id' x).sub_const 0).pow 2).neg).div_const (2 * (v:ℝ))).exp
  rw [gaussianPDFReal_def]
  refine (h.const_mul _).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.neg_apply]
  push_cast
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}

theorem integrable_pdf (hv : v ≠ 0) (hi : Integrable f (gaussianReal 0 v)) :
    Integrable (fun x => gaussianPDFReal 0 v x • f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  simpa only [toReal_gaussianPDF] using hi

theorem parts (hv : v ≠ 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hi : Integrable f (gaussianReal 0 v)) (hi' : Integrable f' (gaussianReal 0 v))
    (hx : Integrable (fun x => x • f x) (gaussianReal 0 v)) :
    (∫ x, x • f x ∂gaussianReal 0 v) = (v:ℝ) • (∫ x, f' x ∂gaussianReal 0 v) := by
  let g (x : ℝ) := f' x - (v:ℝ)⁻¹ • (x • f x)
  have hg : Integrable g (gaussianReal 0 v) := hi'.sub (hx.smul _)
  have hp (x : ℝ) : HasDerivAt (fun t => gaussianPDFReal 0 v t • f t)
      (gaussianPDFReal 0 v x • g x) x := by
    refine ((pdf_deriv v x).fun_smul (hd x)).congr_deriv ?_
    unfold g
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have he : (∫ x, g x ∂gaussianReal 0 v) = 0 := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    exact integral_eq_zero_of_hasDerivAt_of_integrable hp
      (integrable_pdf hv hg) (integrable_pdf hv hi)
  have hm : Integrable (fun x => (v:ℝ)⁻¹ • (x • f x)) (gaussianReal 0 v) := hx.smul _
  unfold g at he
  rw [integral_sub hi' hm, integral_smul, sub_eq_zero] at he
  exact (inv_smul_eq_iff₀ (NNReal.coe_ne_zero.mpr hv)).mp he.symm

theorem integrable_scalar (v : ℝ≥0) : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)

def firstMoment (v : ℝ≥0) : ℝ := ∫ x, |x| ∂gaussianReal 0 v

theorem firstMoment_nonneg (v : ℝ≥0) : 0 ≤ firstMoment v :=
  integral_nonneg fun _ => abs_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
