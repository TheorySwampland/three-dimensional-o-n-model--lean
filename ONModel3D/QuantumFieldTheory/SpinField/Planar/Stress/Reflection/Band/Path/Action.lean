module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Average

/-! A positive radial averaging operator for a single marked vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory
open Construction.WallGate

variable {Ω S T : Finset Site} {M : Model Ω S T} {p : Node Ω → ℝ}

def action (S T : Finset Site) (p : Node Ω → ℝ) (x : Node Ω)
    (F : (Node Ω → ℝ) → ℝ) : ℝ :=
  p x ^ 2 * ∫ t in (0 : ℝ)..1, density S T x t * F (shrink S T x t p)

variable {F G H : (Node Ω → ℝ) → ℝ} {J : Bond Ω → ℝ}

theorem action_mono (hp : Legal S T p) (x : Node Ω)
    (hf : Continuous F) (hg : Continuous G)
    (hb : ∀ q, Legal S T q → F q ≤ G q) :
    action S T p x F ≤ action S T p x G := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine intervalIntegral.integral_mono_on zero_le_one
    (((continuous_density S T x).mul (hf.comp (continuous_shrink S T x p))).intervalIntegrable _ _)
    (((continuous_density S T x).mul (hg.comp (continuous_shrink S T x p))).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hb _ (hp.reduce x ht))
      (density_nonneg _ _ _ ht.1))

theorem action_linear (S T : Finset Site) (p : Node Ω → ℝ) (x : Node Ω)
    (hf : Continuous F) (hg : Continuous G) (c d : ℝ) :
    action S T p x (fun q => c * F q + d * G q) =
      c * action S T p x F + d * action S T p x G := by
  have hc := continuous_density S T x
  have hs := continuous_shrink S T x p
  have he (t : ℝ) : density S T x t * (c * F (shrink S T x t p) + d * G (shrink S T x t p)) =
      c * (density S T x t * F (shrink S T x t p)) +
        d * (density S T x t * G (shrink S T x t p)) := by ring
  unfold action
  simp only [he]
  rw [intervalIntegral.integral_add
    (f := fun t => c * (density S T x t * F (shrink S T x t p)))
    (g := fun t => d * (density S T x t * G (shrink S T x t p)))
    ((continuous_const.mul (hc.mul (hf.comp hs))).intervalIntegrable _ _)
    ((continuous_const.mul (hc.mul (hg.comp hs))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem step_compare {c d : ℝ} (M : Model Ω S T) (hJ : 0 ≤ J)
    (x z : Node Ω) (l : Requests Ω) (p : Node Ω → ℝ)
    (h : ∀ y, source M J y z l p ≤ c * source M J y z [] p +
      (2 * d) * source M (fun e => 2 * J e) y z [] p) :
    step M J x z l p ≤ c * step M J x z [] p +
      d * step M (fun e => 2 * J e) x z [] p := by
  rw [step_eq, step_eq, step_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ =>
    (mul_le_mul_of_nonneg_left (h _) ((graph M).incident_nonneg hJ x e)).trans_eq ?_
  have he : (graph M).incident (fun e => 2 * J e) x e = 2 * (graph M).incident J x e := by
    unfold Network.incident
    split <;> simp
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
