module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Iterate

/-! The derivative of a complex transfer matrix element is the infinitesimal group action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

variable {f g : Wave N L} {A : ℝ} {z : ℂ}

variable {R : Action N d} {p : Option Momentum} {F : Carrier d →ₗ[ℂ] Wave N L}

variable {D : Module.End ℂ (Carrier d)}

def entry (β : ℝ) (T : Turn N) (g : Wave N L) (s : Layer N L) (z : ℂ) : ℂ :=
  iterate β T g (z * Complex.I) L.val s

theorem entire (hβ : 0 ≤ β) (T : Turn N) (g : Wave N L) (s : Layer N L) :
    Differentiable ℂ (entry β T g s) := by
  have hd : Differentiable ℂ (fun z : ℂ => z * Complex.I) :=
    differentiable_id.mul_const _
  exact (ContinuousMap.evalCLM ℂ (M := ℂ) s).differentiable.comp
    ((differentiable hβ T g L.val).comp hd)

theorem real_deriv (hF : IsCopy β b R p E F) (h : i ≠ j) (v : Carrier d)
    (hD : HasDerivAt (fun t => R (Casimir.rot h t) v) (D v) 0) (s : Layer N L) :
    HasDerivAt (fun t : ℝ => entry β (turn h) (F v) s t)
      (((b * Real.exp (-E) : ℝ) : ℂ)^L.val * ((L.val : ℝ) • (F (D v) s))) 0 := by
  have he : (fun t : ℝ => entry β (turn h) (F v) s t) =
      fun t => ((b * Real.exp (-E) : ℝ) : ℂ)^L.val * F (R (Casimir.rot h (L.val * t)) v) s := by
    funext t
    rw [entry, copy_iterate hF, ContinuousMap.smul_apply, smul_eq_mul]
  rw [he]
  have hi : HasDerivAt (fun t : ℝ => (L.val : ℝ) * t) (L.val : ℝ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (L.val : ℝ)
  have hj := hD.scomp_of_eq (0 : ℝ) hi (by simp)
  let U := ((ContinuousMap.evalCLM ℂ (M := ℂ) s).comp F.toContinuousLinearMap).restrictScalars ℝ
  have hu := U.hasFDerivAt.comp_hasDerivAt 0 hj
  rw [map_smul] at hu
  exact hu.const_mul _

theorem deriv_norm (hβ : 0 ≤ β) (hb : 0 < b) (hF : IsCopy β b R p E F)
    (h : i ≠ j) (v : Carrier d) (hD : HasDerivAt (fun t => R (Casimir.rot h t) v) (D v) 0)
    (s : Layer N L) :
    ‖deriv (entry β (turn h) (F v) s) 0‖ =
      (b * Real.exp (-E))^L.val * (L.val * ‖F (D v) s‖) := by
  have hd := (entire hβ (turn h) (F v) s 0).hasDerivAt
  have he := (show HasDerivAt (entry β (turn h) (F v) s)
    (deriv (entry β (turn h) (F v) s) 0) ((0 : ℝ) : ℂ) by
      simpa only [Complex.ofReal_zero] using hd).comp_ofReal
  rw [he.unique (real_deriv hF h v hD s), norm_mul, norm_pow, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
