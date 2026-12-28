module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A real transverse cut can be tested by polynomials in the cosine.
Only the two neighboring character moments enter multiplication by
this coordinate. No density assumption on a spectral measure is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open scoped Polynomial

structure Data (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  μ : Measure X
  integrable : ∀ f : X → ℂ, Continuous f → Integrable f μ
  density : X → ℂ
  continuous : Continuous density
  phase : ℤ → X → ℂ
  regular : ∀ j, Continuous (phase j)
  unit : ∀ j x, ‖phase j x‖ = 1
  y : X → ℝ
  coordinate : Continuous y
  range : ∀ x, y x ∈ Icc (-1) 1
  next : ∀ j x, (y x : ℂ) * phase j x = (phase (j+1) x + phase (j-1) x) / 2

namespace Data

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (D : Data X)

def term (f : ℝ → ℝ) (j : ℤ) (x : X) : ℂ :=
  (f (D.y x) : ℂ) * D.phase j x * D.density x

def test (f : ℝ → ℝ) (j : ℤ) : ℂ := ∫ x, D.term f j x ∂D.μ

theorem integrable_term {f : ℝ → ℝ} (hf : Continuous f) (j : ℤ) :
    Integrable (D.term f j) D.μ :=
  D.integrable _ (((Complex.continuous_ofReal.comp (hf.comp D.coordinate)).mul
    (D.regular j)).mul D.continuous)

theorem test_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (j : ℤ) :
    D.test (fun y => f y + g y) j = D.test f j + D.test g j := by
  rw [test, test, test, ← integral_add (D.integrable_term hf j) (D.integrable_term hg j)]
  exact integral_congr_ae (.of_forall fun x => by simp only [term, Complex.ofReal_add, add_mul])

theorem test_const (c : ℝ) (j : ℤ) :
    D.test (fun _ => c) j = (c : ℂ) * ∫ x, D.phase j x * D.density x ∂D.μ := by
  simp only [test, term, mul_assoc, integral_const_mul]

theorem test_mul {f : ℝ → ℝ} (hf : Continuous f) (j : ℤ) :
    D.test (fun y => f y * y) j = (D.test f (j+1) + D.test f (j-1)) / 2 := by
  rw [test, test, test, ← integral_add (D.integrable_term hf _) (D.integrable_term hf _),
    ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [term, Complex.ofReal_mul]
  rw [mul_assoc (f (D.y x) : ℂ) (D.y x : ℂ), D.next]
  ring

theorem test_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (j : ℤ)
    (ε : ℝ) (he : ∀ y ∈ Icc (-1:ℝ) 1, |f y - g y| ≤ ε) :
    ‖D.test f j - D.test g j‖ ≤ ε * ∫ x, ‖D.density x‖ ∂D.μ := by
  rw [test, test, ← integral_sub (D.integrable_term hf j) (D.integrable_term hg j),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((D.integrable _ D.continuous).norm.const_mul ε) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [term, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, D.unit, mul_one]
  exact mul_le_mul_of_nonneg_right (he _ (D.range x)) (norm_nonneg _)

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
