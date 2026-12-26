module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Positive
import Mathlib.Tactic

/-! Cauchy for the positive transfer on the two endpoints bounds the
squared stationary average by the periodic quadratic form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

def pair (β : ℝ) (u : ℕ) (F : Path N L m → ℝ) :=
  ∫ s, ∫ t, F s * join β u s t * F t ∂base N L β m ∂base N L β m

theorem square (hβ : 0 ≤ β) (hm : 0 < m) (hu : 0 < u)
    {F : Path N L m → ℝ} (hF : Continuous F) :
    (∫ s, F s ∂base N L β m)^2 ≤ pair β u F := by
  let μ := base N L β m
  let f : C(Path N L m, ℂ) := ⟨fun s => (F s : ℂ), Complex.continuous_ofReal.comp hF⟩
  have hd : Charge.dot μ f 1 = ((∫ s, F s ∂μ : ℝ) : ℂ) := by
    simp only [Charge.dot, f, ContinuousMap.coe_mk, Complex.conj_ofReal, ContinuousMap.one_apply,
      mul_one, integral_complex_ofReal]
  have hp : Charge.dot μ f (Charge.op μ (link N L β m u) f) = (pair β u F : ℂ) := by
    rw [Charge.dot_op]
    simp only [link, ContinuousMap.coe_mk, f, Complex.conj_ofReal, ← Complex.ofReal_mul,
      integral_complex_ofReal, pair]
    rfl
  have he := (positive_link N L hβ hm hu).schwarz f 1
  rw [constant_link N L β hm hu, hd, hp, Charge.dot_self, Complex.ofReal_re,
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  simpa only [ContinuousMap.one_apply, norm_one, one_pow, integral_const, probReal_univ,
    one_smul, mul_one] using he

theorem path_square (hβ : 0 ≤ β) (hm : 0 < m) (hu : 0 < u)
    {F : Path N L m → ℝ} (hF : Continuous F) :
    Increment.path β m F ^ 2 ≤ pair β u (fun s => F s * Increment.density β m s) :=
  square hβ hm hu (hF.mul (Increment.continuous_density N L β m))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
