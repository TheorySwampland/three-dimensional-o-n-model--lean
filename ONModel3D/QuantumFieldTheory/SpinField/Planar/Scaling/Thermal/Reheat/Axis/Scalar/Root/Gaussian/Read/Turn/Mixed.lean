module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Root
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The mixed score readings are multilinear in the velocities. A linear change
of the velocity labels is a tensor contraction of the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior
open Stress.Shear.Net.Law Stress.Shear.Net.Law.Limit
open Stress.Fixed.Construction.Mesh.Grid (dimension twelfth noise noise_integral)
open MvPolynomial (eval C X)

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The second joint cumulant of a linear functional. -/
def second (E : A →ₗ[ℝ] ℝ) : (Fin 2 → A) →ₘₗ[ℝ] ℝ := by
  refine .mk' (fun x => E (x 0 * x 1) - E (x 0) * E (x 1)) (fun p i u v => ?_) (fun p i c u => ?_)
  · fin_cases i <;> simp [add_mul,mul_add] <;> ring
  · fin_cases i <;> simp <;> ring

/-- The third joint cumulant of a linear functional. -/
def third (E : A →ₗ[ℝ] ℝ) : (Fin 3 → A) →ₘₗ[ℝ] ℝ := by
  refine .mk' (fun x => E (x 0 * x 1 * x 2) - E (x 0 * x 1) * E (x 2) -
    E (x 0 * x 2) * E (x 1) - E (x 1 * x 2) * E (x 0) + 2 * E (x 0) * E (x 1) * E (x 2))
    (fun p i u v => ?_) (fun p i c u => ?_)
  · fin_cases i <;> simp [add_mul,mul_add] <;> ring
  · fin_cases i <;> simp <;> ring

end Algebra

variable {I : Type} [Fintype I] {q : ProbabilityMeasure (Data I)} {c B : ℝ}

theorem polynomial_integrable (hc : 0 < c) (hB : 1 ≤ B)
    (hq : ∀ k, Controlled q c B (fun x => x k)) (p : MvPolynomial (Key I) ℝ) :
    Integrable (fun x => eval x p) q.toMeasure := by
  have h : Joint (fun _ : ℕ => q) q := ⟨tendsto_const_nhds,c,B,hc,hB,hq,.of_forall fun _ => hq⟩
  obtain ⟨P,c,B,hP,he,_⟩ := h.path
  have := (polynomial_tame hP p).integrable OnePoint.infty
  rwa [he] at this

theorem weighted_integrable (hc : 0 < c) (hB : 1 ≤ B)
    (hq : ∀ k, Controlled q c B (fun x => x k)) (y : I × Fin 2 → ℝ)
    (p : MvPolynomial (Key I) ℝ) :
    Integrable (fun x => eval x p * likelihood signal y x) q.toMeasure := by
  have hm : Continuous fun x : Data I => likelihood signal y x := by
    unfold likelihood signal
    fun_prop
  refine (polynomial_integrable hc hB hq p).mul_bdd (c := 1) hm.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [likelihood,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
  have : 0 ≤ ∑ i, (y i - signal i x)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The posterior mean on polynomials of the table. -/
def mean (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ k, Controlled q c B (fun x => x k))
    (y : I × Fin 2 → ℝ) : MvPolynomial (Key I) ℝ →ₗ[ℝ] ℝ where
  toFun p := posterior q signal y (fun x => eval x p)
  map_add' p r := by
    unfold posterior
    rw [← add_div,← integral_add (weighted_integrable hc hB hq y p)
      (weighted_integrable hc hB hq y r)]
    simp only [map_add,add_mul]
  map_smul' t p := by
    unfold posterior
    rw [RingHom.id_apply,smul_eq_mul,← mul_div_assoc,← integral_const_mul]
    simp only [MvPolynomial.smul_eval,mul_assoc]

/-- The score of one label as a polynomial of the table. -/
def scoreForm (y : I × Fin 2 → ℝ) (i : I) (b : Axis) : MvPolynomial (Key I) ℝ :=
  ∑ j : Fin 2, (C (y (i,j)) - X (signalIndex (i,j))) * X (velocityIndex i b j)

omit [Fintype I] in
theorem scoreForm_eval (y : I × Fin 2 → ℝ) (i : I) (b : Axis) (x : Data I) :
    eval x (scoreForm y i b) = score signal velocity y i b x := by
  simp [scoreForm,score,signal,velocity]

/-- Velocities with a linear change of their labels. -/
def combined (R : Axis → Axis → ℝ) (i : I) (c : Axis) (j : Fin 2) (x : Data I) : ℝ :=
  ∑ b, R c b * velocity i b j x

omit [Fintype I] in
theorem combined_score (R : Axis → Axis → ℝ) (y : I × Fin 2 → ℝ) (i : I) (c : Axis) :
    score signal (combined R) y i c = fun x => eval x (∑ b, R c b • scoreForm y i b) := by
  funext x
  simp only [map_sum,MvPolynomial.smul_eval,scoreForm_eval,score,combined,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring

theorem mixed_combined (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ k, Controlled q c B (fun x => x k))
    (R : Axis → Axis → ℝ) (y : I × Fin 2 → ℝ) :
    ∀ (n : ℕ) (i : Fin n → I) (d : Fin n → Axis),
      mixed q signal (combined R) y n i d =
        ∑ b : Fin n → Axis, (∏ k, R (d k) (b k)) * mixed q signal velocity y n i b := by
  let E := mean hc hB hq y
  have hs (i : I) (b : Axis) : score signal velocity y i b = fun x => eval x (scoreForm y i b) :=
    funext fun x => (scoreForm_eval y i b x).symm
  have hE (p : MvPolynomial (Key I) ℝ) : E p = posterior q signal y (fun x => eval x p) := rfl
  have hm (p r : MvPolynomial (Key I) ℝ) : (fun x => eval x p) * (fun x => eval x r) =
      fun x => eval x (p * r) := funext fun x => (map_mul (eval x) p r).symm
  have key {n : ℕ} (F : (Fin n → MvPolynomial (Key I) ℝ) →ₘₗ[ℝ] ℝ) (i : Fin n → I)
      (d : Fin n → Axis) : F (fun k => ∑ b, R (d k) b • scoreForm y (i k) b) =
        ∑ b : Fin n → Axis, (∏ k, R (d k) (b k)) * F fun k => scoreForm y (i k) (b k) := by
    rw [F.map_sum]
    exact Finset.sum_congr rfl fun b _ => F.map_smul_univ _ _
  rintro (_ | (_ | (_ | (_ | n)))) i d
  · simp [mixed]
  · simp [mixed]
  · refine Eq.trans ?_ ((key (second E) i d).trans (Finset.sum_congr rfl fun b _ => ?_))
    · simp only [mixed,combined_score,hm]
      rfl
    · simp only [mixed,hs,hm]
      rfl
  · refine Eq.trans ?_ ((key (third E) i d).trans (Finset.sum_congr rfl fun b _ => ?_))
    · simp only [mixed,combined_score,hm]
      rfl
    · simp only [mixed,hs,hm]
      rfl
  · simp [mixed]

theorem mixed_integrable (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ k, Controlled q c B (fun x => x k))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (x : I × Fin 2 → ℝ) :
    Integrable (fun ξ => mixed q signal velocity (x + ξ) n i b) (noise I) := by
  have hs (k : I × Fin 2) : Controlled q c B (signal k) := hq (signalIndex k)
  have hv (j d l) : Controlled q c B (velocity j d l) := hq (velocityIndex j d l)
  have hm : Measurable fun ξ => mixed q signal velocity (x + ξ) n i b :=
    (measurable_mixed q (fun k => (hs k).measurable)
      (fun j d l => (hv j d l).measurable) n i b).comp (measurable_const.add measurable_id)
  have hi : Integrable (fun ξ => mixedCost c B ^ 2 * (5 * dimension I) ^ 6 *
      (1 + twelfth x + twelfth ξ)) (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hj : Integrable (fun ξ => mixed q signal velocity (x + ξ) n i b ^ 2) (noise I) :=
    hi.mono_nonneg (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
      (.of_forall (mixed_sq_noise hc hB hs hv n i b x))
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj).integrable (by norm_num)

theorem mean_combined (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ k, Controlled q c B (fun x => x k))
    (R : Axis → Axis → ℝ) (n : ℕ) (i : Fin n → I) (d : Fin n → Axis) (x : I × Fin 2 → ℝ) :
    meanMixed q signal (combined R) n i d x =
      ∑ b : Fin n → Axis, (∏ k, R (d k) (b k)) * meanMixed q signal velocity n i b x := by
  simp only [meanMixed,mixed_combined hc hB hq]
  rw [integral_finsetSum _ fun b _ => (mixed_integrable hc hB hq n i b x).const_mul _]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
