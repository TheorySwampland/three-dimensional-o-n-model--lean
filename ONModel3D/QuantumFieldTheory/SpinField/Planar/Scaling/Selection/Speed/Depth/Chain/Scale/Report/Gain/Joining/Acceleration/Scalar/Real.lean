module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Constraint
import Mathlib.Tactic.Positivity

/-! Recover the real equations, including the terminal
condition in finite trials, from one complex family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Metric

variable {M : ℕ} {C b D γ L s r : ℝ} {d : Data E F}
    {start : ℝ → F → E} {advance : ℝ → E → E}
    (p : Curve M C b D γ L s r d start advance)
    {t : ℝ} {P : AddSubgroup E} {Q : AddSubgroup F}


namespace Curve

variable (ht : (t:ℂ) ∈ ball (0:ℂ) s)
include ht

theorem first (m : ℕ → Bool) :
    p.activity m t 0 = start t (p.input m t) := by
  apply real_isometry.injective
  rw [(p.recover ht m).2,← p.seed_form.read,(p.recover ht m).1]
  exact (tower d).initial _ _ _ _ (p.path.solves m t ht).fixed

theorem step_eq (m : ℕ → Bool) (j : ℕ) (hj : m j = true) :
    p.activity m t (j+1) = advance t (p.activity m t j) := by
  apply real_isometry.injective
  rw [(p.recover ht m).2,← p.step_form.read,(p.recover ht m).2]
  exact (tower d).layer _ _ _ _ (p.path.solves m t ht).fixed hj

theorem background :
    Background (start t) (fun _ => advance t) (p.input full t) (p.activity full t) :=
  ⟨p.first ht full,fun j => p.step_eq ht full j rfl⟩

theorem terminal (m : ℕ) : d.Q m (p.activity (stop m) t m) = 0 := by
  apply real_isometry.injective
  rw [← extend_embed,(p.recover ht (stop m)).2,map_zero]
  exact (p.path.stopped ht m).2.2

theorem input_le (m : ℕ → Bool) : ‖p.input m t‖ ≤ price C L * ‖t‖ := by
  rw [← embed_norm,(p.recover ht m).1,← Complex.norm_real t]
  exact p.path.v_le ht m

theorem activity_le (m : ℕ → Bool) (j : ℕ) :
    ‖p.activity m t j‖ ≤ 2 * price C L * ‖t‖ * rate b D γ^j := by
  rw [← embed_norm,(p.recover ht m).2,← Complex.norm_real t,mul_assoc 2,mul_assoc 2]
  exact p.path.B_le ht m j

end Curve


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
