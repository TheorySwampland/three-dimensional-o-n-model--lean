module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Grid

/-! The actual sine readings give a common right inverse to the
exterior tests at every microscopic cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

open Finset MeasureTheory
open NonGaussian.Pairing (IntegrableWords)

variable {I : Type*} [Fintype I] [DecidableEq I] {μ : FieldLaw 2} {n : ℕ}
  {ε C : ℝ} {u v : I → List (SpinTest 2)}

theorem integrable_dual (h : IntegrableWords μ) (i j : I) :
    Integrable (fun ω => word 0 (u i) ω * dual μ u v ε j ω) μ.toMeasure := by
  simp only [dual, mul_sum]
  refine integrable_finsetSum _ fun k _ => ?_
  have he := (integrable_product h (u i) (v k) ε).const_mul ((matrix μ u v ε)⁻¹ k j)
  simpa only [mul_left_comm] using he

variable {U V : Fin n → I → List (SpinTest 2)}
  (he : 0 < ε) (hm : ∀ i, matrix μ (U i) (V i) ε ∈ region ε C (V i))

def grid : Grid n I where
  read i := dual μ (U i) (V i) ε
  continuous i := continuous_dual μ (U i) (V i) ε
  B := C
  bound i j ω := (dual_bound he j ω).trans (hm i).2.le

/-- The map `c ↦ ∑ j, c j • read i j` is the microscopic injection.
Its pairing with each exterior test gives the corresponding coordinate. -/
theorem project (h : IntegrableWords μ) (i : Fin n) (j : I) (c : I → ℝ) :
    (∫ ω, word 0 (U i j) ω * (grid he hm).apply i ((grid he hm).sample ω) c
      ∂μ.toMeasure) = c j := by
  change (∫ ω, word 0 (U i j) ω *
    (∑ a, dual μ (U i) (V i) ε a ω * c a) ∂μ.toMeasure) = _
  simp only [mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun a _ => (integrable_dual (u := U i) (v := V i) (ε := ε) h j a).mul_const (c a))]
  simp [integral_mul_const, reads h (hm i).1]

theorem local_read {i : Fin n} {ω ω' : Field 2}
    (h : ∀ j, ∀ f ∈ V i j, ω f = ω' f) (j : I) :
    (grid he hm).read i j ω = (grid he hm).read i j ω' :=
  dual_congr h j

theorem reversal {i : Fin n} {σ : ℝ} (hs : ∀ j, (-1:ℝ)^(V i j).length = σ)
    (j : I) (ω : Field 2) :
    (grid he hm).read i j (-ω) = σ * (grid he hm).read i j ω :=
  dual_parity hs j ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
