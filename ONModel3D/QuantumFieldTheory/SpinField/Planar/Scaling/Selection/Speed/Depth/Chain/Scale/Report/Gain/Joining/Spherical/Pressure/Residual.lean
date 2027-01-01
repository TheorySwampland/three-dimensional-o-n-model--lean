module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
import Mathlib.Tactic.Abel

/-! In a sector an estimate at zero only needs the restriction
of the derivative, even when the full transfer is nonlinear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Reference.Boundary
open scoped Topology
variable {V W E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r K s a : ℝ}
    {U : E → F} {D : E → E →L[ℝ] F}
    {I : V →L[ℝ] E} {J : W →L[ℝ] F} {A : V →L[ℝ] W} {T : V → W}

def differenceNorm (f g : V →L[ℝ] E) := ‖f-g‖

theorem residual (h : Regular U D r K) (hs : s ≤ r)
    (hi : ∀ x, ‖I x‖ ≤ ‖x‖) (hj : ∀ y, ‖J y‖ = ‖y‖)
    (he : ∀ x, ‖x‖ ≤ s → J (T x) = U (I x))
    (ha : differenceNorm ((D 0).comp I) (J.comp A) ≤ a)
    {x y : V} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖T x - A x - (T y - A y)‖ ≤ (K*s+a)*‖x-y‖ := by
  have hm := Response.residual h hs (J := D 0) (a := 0) (by simp)
    ((hi x).trans hx) ((hi y).trans hy)
  rw [add_zero,← map_sub I] at hm
  have hu : J (T x - A x - (T y - A y)) =
      (U (I x) - D 0 (I x) - (U (I y) - D 0 (I y))) +
        ((D 0).comp I - J.comp A) (x-y) := by
    simp only [map_sub,he x hx,he y hy,_root_.sub_apply,
      ContinuousLinearMap.comp_apply]
    abel
  rw [← hj,hu,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hm.trans (mul_le_mul_of_nonneg_left
    (hi _) (mul_nonneg h.nonneg ((norm_nonneg _).trans hx))))
    (((D 0).comp I - J.comp A).le_of_opNorm_le ha _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
