module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
import Mathlib.Tactic.Positivity

/-! A weighted norm bound for the derivative change after real compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Spherical.Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {I : V →L[ℝ] ↥(c.space ℂ G)} {P : ↥(d.space ℂ H) →L[ℝ] W}
    {U : V ≃L[ℝ] V} {T : W ≃L[ℝ] W}

variable [∀ i, CompleteSpace (H i)]
    {R M : ℝ} {f : ↥(c.space ℂ G) → ↥(d.space ℂ H)}

def price (R M : ℝ) := geometric * cost R M

theorem nonnegative (hr : 0 < R) (hm : 0 ≤ M) : 0 ≤ price R M := by
  have hg : 0 ≤ geometric := by simpa using geometric_bound ∅
  unfold price cost
  positivity

theorem Expansion.bound_real (h : Expansion r s f R M)
    (hi : Input I U r) (ho : Output P T s) (hc : ‖I‖ ≤ 1)
    (hr : 0 < R) (hm : 0 ≤ M) {x : V} (hx : ‖x‖ ≤ R) (y : V) :
    ‖T ((Cauchy.compress I P (fderiv ℂ f (I x)) - Cauchy.compress I P (fderiv ℂ f 0)) y)‖ ≤
      price R M * ‖x‖ * ‖U y‖ := by
  have hp := nonnegative hr hm
  have hu := Cauchy.apply_le I hc x
  have hw := h.weighted hr hm (hu.trans hx) (norm_nonneg _) (hi y)
  rw [← map_sub]
  refine ho _ _ (by positivity) (hw.mono ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
