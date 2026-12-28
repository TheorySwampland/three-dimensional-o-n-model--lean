module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Operator
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Analytic dependence of the truncated operator on angle and displacement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

namespace Modes

variable (D : Modes K C R) (π : Rep K H)

private def complexify (f : C(K, ℝ)) : C(K, ℂ) :=
  ⟨fun u => (f u : ℂ), by fun_prop⟩

private def exponent (z t x y : ℂ) : C(K, ℂ) :=
  -(R * time z t x) • complexify D.energy +
    (Complex.I * R) • (space z t x • complexify D.px + y • complexify D.py)

private theorem symbol_eq_exp (z t x y : ℂ) :
    D.symbol z t x y = NormedSpace.exp (D.exponent z t x y) := by
  apply ContinuousMap.ext
  intro u
  let ev := ContinuousMap.evalAlgHom ℂ ℂ (X := K) u
  have he : Continuous ev := continuous_eval_const u
  change _ = ev (NormedSpace.exp _)
  rw [NormedSpace.map_exp ev he, ← Complex.exp_eq_exp_ℂ]
  change multiplier R z t x y (D.energy u) (D.px u) (D.py u) =
    Complex.exp (-(R * time z t x) * D.energy u +
      Complex.I * R * (space z t x * D.px u + y * D.py u))
  rw [multiplier, neg_mul]

/-- This also covers holomorphic shears of the point coordinates.
No energy moment is required because the spectral coordinates are cut off. -/
theorem differentiableAt_transfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : V} {z t x y : V → ℂ} (hz : DifferentiableAt ℂ z a)
    (ht : DifferentiableAt ℂ t a) (hx : DifferentiableAt ℂ x a) (hy : DifferentiableAt ℂ y a) :
    DifferentiableAt ℂ (fun w => D.transfer π (z w) (t w) (x w) (y w)) a := by
  have hF : DifferentiableAt ℂ (fun w => D.exponent (z w) (t w) (x w) (y w)) a := by
    unfold exponent time space
    fun_prop
  have hG : DifferentiableAt ℂ (fun w => D.symbol (z w) (t w) (x w) (y w)) a := by
    simp only [symbol_eq_exp]
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp a hF
  let L : C(K, ℂ) →L[ℂ] (H →L[ℂ] H) :=
    { toFun := π
      map_add' := map_add π
      map_smul' := fun c f => map_smul π c f
      cont := map_continuous π }
  exact L.differentiableAt.comp a hG

theorem differentiable_transfer (t x y : ℂ) :
    Differentiable ℂ (fun z => D.transfer π z t x y) :=
  fun _ => D.differentiableAt_transfer π differentiableAt_id
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)

end Modes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
