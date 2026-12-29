module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Polynomial.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Words
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The evaluated linear and quadratic insertions integrate to a single
square on the two angle copies. The real weight need not have a sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral
open Thermal.Infrared.Replica.Matching (charge)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem linear_value {P : X → XY.Charge Site} {w : X → ℝ}
    (hi : Integrable (fun x => w x • tensor (test (P x)) (test (P x))) μ)
    (hs : Integrable (fun x => w x • test (P x * P x)) μ) (x y : Site → Circle) :
    (∫ u, w u • tensor (test (P u)) (test (P u)) ∂μ) (x/y,x*y) =
      (1/2:ℝ) * ((∫ u, w u • test (P u * P u) ∂μ) x +
        (∫ u, w u • test (P u * P u) ∂μ) y) := by
  have hf (ξ : Site → Circle) : Integrable (fun u => (w u • test (P u * P u)) ξ) μ :=
    (ContinuousMap.evalCLM ℝ ξ).integrable_comp hs
  rw [ContinuousMap.integral_apply hi,ContinuousMap.integral_apply hs,
    ContinuousMap.integral_apply hs,← integral_add (hf x) (hf y),← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [ContinuousMap.smul_apply,smul_eq_mul,diagonal_apply]
  ring

private theorem quadratic_value {P : X → XY.Charge Site} {w : X → ℝ}
    (hi : Integrable (fun z => (w z.1*w z.2) • combo (P z.1) (P z.2)) (μ.prod μ))
    (hs : Integrable (fun x => w x • test (P x * P x)) μ) (x y : Site → Circle) :
    (∫ z, (w z.1*w z.2) • combo (P z.1) (P z.2) ∂μ.prod μ) (x/y,x*y) =
      (∫ u, w u • test (P u * P u) ∂μ) x * (∫ u, w u • test (P u * P u) ∂μ) y := by
  let f (ξ : Site → Circle) (u : X) := (w u • test (P u * P u)) ξ
  have hf (ξ) : Integrable (f ξ) μ := (ContinuousMap.evalCLM ℝ ξ).integrable_comp hs
  have hi₁ := (hf x).mul_prod (hf y)
  have hi₂ := (hf y).mul_prod (hf x)
  rw [ContinuousMap.integral_apply hi,ContinuousMap.integral_apply hs,ContinuousMap.integral_apply hs]
  calc
    _ = (1/2:ℝ) * ∫ z, f x z.1 * f y z.2 + f y z.1 * f x z.2 ∂μ.prod μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [f,ContinuousMap.smul_apply,smul_eq_mul,combo_apply]
      ring
    _ = _ := by
      rw [integral_add hi₁ hi₂,integral_prod_mul,integral_prod_mul]
      unfold f
      ring

theorem square_poly {m : ℕ} (q : Fin m → Bool) {a : X → Fin m → Site}
    (ha : Measurable a) {w : X → ℝ} (hw : Integrable w μ) (t : ℝ) :
    let P x := charge q (a x)
    Replica.Square (1 + (2*t) • (∫ x, w x • tensor (test (P x)) (test (P x)) ∂μ) +
      t^2 • (∫ z, (w z.1*w z.2) • combo (P z.1) (P z.2) ∂μ.prod μ)) := by
  intro P
  have hi := words q q ha ha hw
  have hs := one_square q ha hw
  have hc : Integrable (fun z => (w z.1*w z.2) • combo (P z.1) (P z.2)) (μ.prod μ) := by
    have hh := two_product q q (ha.comp measurable_fst) (ha.comp measurable_snd) (hw.mul_prod hw)
    let swap := ContinuousMap.compCLM ℝ ℝ
      (⟨Prod.swap,continuous_swap⟩ : C((Site → Circle) × (Site → Circle), (Site → Circle) × (Site → Circle)))
    have hs' : Integrable (fun z => (w z.1*w z.2) •
        tensor (test (P z.1 / P z.2)) (test (P z.1 * P z.2))) (μ.prod μ) := by
      refine (swap.integrable_comp hh).congr (ae_of_all _ fun z => ?_)
      ext u
      exact congrArg (fun r => (w z.1 * w z.2) * r) (mul_comm
        (test (P z.1 * P z.2) u.2) (test (P z.1 / P z.2) u.1))
    refine ((hh.add hs').smul (1/2:ℝ)).congr (ae_of_all _ fun z => ?_)
    change (1/2:ℝ) • ((w z.1*w z.2) • tensor (test (P z.1 * P z.2)) (test (P z.1/P z.2)) +
      (w z.1*w z.2) • tensor (test (P z.1 / P z.2)) (test (P z.1 * P z.2))) = _
    rw [← smul_add,smul_comm]
    rfl
  refine ⟨1 + t • (∫ x, w x • test (P x * P x) ∂μ),fun x y => ?_⟩
  simp only [ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,
    smul_eq_mul,linear_value (P := P) hi hs,quadratic_value (P := P) hc hs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
