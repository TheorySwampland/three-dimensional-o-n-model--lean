module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Regular
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From a uniform complex ball bound to the real estimates used in
source tuning. Real directions may form a subspace, and the output
may be a real linear reading of a complex vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy

open Tuning

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def price (r M : ℝ) := max (2*(2*M/r)/r) (2*(2*(2*M/r)/r)/r)

theorem apply_le (L : V →L[ℝ] W) (hl : ‖L‖ ≤ 1) (x : V) : ‖L x‖ ≤ ‖x‖ :=
  (L.le_of_opNorm_le hl x).trans_eq (one_mul _)

theorem regular {f : E → F} {r M : ℝ} (hr : 0 < r) (h : Disk f (5*r) M)
    (I : V →L[ℝ] E) (P : F →L[ℝ] W) (hi : ‖I‖ ≤ 1) (hp : ‖P‖ ≤ 1) :
    Regular (fun x => P (f (I x))) (fun x => compress I P (fderiv ℂ f (I x))) r (price r M) ∧
      ∀ x, ‖x‖ ≤ r+r → ‖compress I P (fderiv ℂ f (I x))‖ ≤ 2*M/r := by
  let J := compress I P
  let K := compress I J
  have hj : ‖J‖ ≤ 1 := norm_compress I P hi hp
  have hk : ‖K‖ ≤ 1 := norm_compress I J hi hj
  have h0 : Disk f (r+r+r+r+r) M := by rwa [show r+r+r+r+r = 5*r by linarith]
  have h1 := h0.shrink hr
  have h2 := h1.shrink hr
  have h3 : 0 ≤ 2*(2*(2*M/r)/r)/r := div_nonneg (mul_nonneg zero_le_two h2.nonneg) hr.le
  have hI (x : V) (hx : ‖x‖ ≤ r+r) : ‖I x‖ ≤ r+r := (apply_le I hi x).trans hx
  refine ⟨⟨hr.le,h2.nonneg.trans (le_max_left _ _),?_,
    fun x => K (fderiv ℂ (fderiv ℂ f) (I x)),?_,?_⟩,?_⟩
  · intro x hx
    exact restricted I P (h0.analytic _ (by linarith [hI x hx])).differentiableAt.hasFDerivAt
  · intro x hx
    refine ⟨restricted I J (h1.analytic _ (by linarith [hI x hx])).differentiableAt.hasFDerivAt,
      (apply_le K hk _).trans ?_⟩
    exact (h2.bound _ (by linarith [hI x hx])).trans (le_max_left _ _)
  · intro x hx y hy
    rw [← map_sub]
    refine (apply_le K hk _).trans ((h2.lipschitz hr (hI x hx) (hI y hy)).trans ?_)
    rw [← map_sub]
    exact mul_le_mul (le_max_right _ _) (apply_le I hi _) (norm_nonneg _)
      (h3.trans (le_max_right _ _))
  · intro x hx
    exact (apply_le J hj _).trans (h1.bound _ (by linarith [hI x hx]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
