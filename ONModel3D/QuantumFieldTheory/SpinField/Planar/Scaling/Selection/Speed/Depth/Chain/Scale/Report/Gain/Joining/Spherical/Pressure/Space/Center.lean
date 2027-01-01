module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Scalar

/-! The centered operator is the original reading minus the
vacuum channel, so its price is the sum of their operator prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {X : Type} [Fintype X] {c : Canvas X}
    {G : Finset X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : Finset X → ℕ} {A B D R : ℝ} {H : Gas X} {N : X → Finset X}
    {a : ∀ s, G s →L[ℂ] ℂ}

def center (v : ∀ s, G s →L[ℂ] E) (a : ∀ s, G s →L[ℂ] ℂ) (e : E)
    (s : Finset X) := v s - (a s).smulRight e

omit [Fintype X] in
theorem center_norm (v : ∀ s, G s →L[ℂ] E) (e : E) {s : Finset X}
    (hv : ‖v s‖ * exp (2 * (d s : ℝ)) ≤ A)
    (ha : ‖a s‖ * exp (3 * (d s : ℝ)) ≤ D) :
    ‖center v a e s‖ * exp (2 * (d s : ℝ)) ≤ A + D * ‖e‖ := by
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
  rw [add_mul,ContinuousLinearMap.norm_smulRight_apply,mul_right_comm ‖a s‖]
  have hh : 2 * (d s : ℝ) ≤ 3 * (d s : ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact add_le_add hv (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (norm_nonneg _)).trans ha)
    (norm_nonneg _))

def mass (c : Canvas X) (v : ∀ s, G s →L[ℂ] E) (a : ∀ s, G s →L[ℂ] ℂ) (e : E)
    (z : ↥(c.space ℂ G)) (s : Finset X) := ‖center v a e s (c.atSet ℂ G s z)‖

theorem mass_bound (v : ∀ s, G s →L[ℂ] E) (e : E) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hv : ∀ s ∈ c.live, ‖v s‖ * exp (2 * (d s : ℝ)) ≤ A)
    (h : ∀ s ∈ c.live, ‖a s‖ * exp (3 * (d s : ℝ)) ≤ D)
    (z : ↥(c.space ℂ G)) (x : X) :
    ∑ s ∈ c.live with x ∈ s, mass c v a e z s * exp (2 * (d s : ℝ)) ≤
      (A + D * ‖e‖) * ‖z‖ :=
  root (center v a e) (add_nonneg ha (mul_nonneg hd (norm_nonneg _)))
    (fun s hs => center_norm v e (hv s hs) (h s hs)) z x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
