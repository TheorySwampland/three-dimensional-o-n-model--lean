module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A direction can be measured in an arbitrarily large spatial
weight. The constant for the derivative change is independent of
the norm and the inverse norm of that weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

variable {f : ↥(c.space ℂ G) → ↥(d.space ℂ H)} {k : ℕ}

variable {R M : ℝ}

namespace Expansion

variable (h : Expansion r s f R M) {x : ↥(c.space ℂ G)}

variable [∀ i, CompleteSpace (H i)]

include h in
theorem weighted (hr : 0 < R) (hm : 0 ≤ M) (hx : ‖x‖ ≤ R)
    (hb : 0 ≤ B) (hv : Weighted r v B) :
    Weighted s ((fderiv ℂ f x - fderiv ℂ f 0) v)
      (geometric * (cost R M * ‖x‖ * B)) := by
  have hc : 0 ≤ cost R M := by unfold cost; positivity
  have hu (k : ℕ) (hk : k ∈ h.support) :
      Weighted s ((fderiv ℂ (h.terms k) x - fderiv ℂ (h.terms k) 0) v)
        (exp (-(k:ℝ)/2)*(cost R M * ‖x‖ * B)) :=
    (h.region k hk).error (mul_nonneg hc (norm_nonneg _))
      ((h.bound k hk).analytic x (by linarith))
      ((h.bound k hk).analytic 0 (by rw [norm_zero]; linarith))
      (disk hr (h.bound k hk) hx) hb hv
  rw [h.subtract hr hx]
  refine (Weighted.sum hu).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (geometric_bound _) (by positivity)

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
