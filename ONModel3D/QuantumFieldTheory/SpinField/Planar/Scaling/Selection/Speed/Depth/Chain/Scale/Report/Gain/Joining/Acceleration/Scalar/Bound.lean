module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Real
import Mathlib.Tactic.Positivity

/-! The norm bounds are simultaneous in the stopping mask,
input coordinate and generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}

variable {seed : ι → ℝ → F → E} {step : ℝ → E → E}


namespace Common

variable (p : Common M C b D γ L s r d seed step)
    {t : ℝ} {m : ℕ → Bool}


def input (m : ℕ → Bool) (t : ℝ) (i : ι) := p.curve.input m t i

def activity (m : ℕ → Bool) (t : ℝ) (i : ι) (j : ℕ) := p.curve.activity m t j i

def size (C L : ℝ) := 2 * price C L

include p in
theorem positive : 0 < s := p.curve.path.patch.positive

include p in
theorem cost : 0 < size C L := mul_pos two_pos (price_pos _ p.curve.path.patch.cost)

include p in
theorem disk : ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) ∈ Metric.ball (0:ℂ) s := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  exact ht.eventually (Metric.ball_mem_nhds _ p.positive)

variable (ht : (t:ℂ) ∈ Metric.ball (0:ℂ) s)
include ht

theorem input_bound (m : ℕ → Bool) :
    ‖p.curve.input m t‖ ≤ size C L * ‖t‖ := by
  have hh := price_pos C p.curve.path.patch.cost
  exact (p.curve.input_le ht m).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh.le one_le_two) (norm_nonneg _))

theorem input_le (m : ℕ → Bool) (i : ι) : ‖p.input m t i‖ ≤ size C L * ‖t‖ :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero (p.curve.input m t) i).trans
    (p.input_bound ht m)

theorem activity_le (m : ℕ → Bool) (i : ι) (j : ℕ) :
    ‖p.activity m t i j‖ ≤ size C L * ‖t‖ * rate b D γ^j :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero (p.curve.activity m t j) i).trans
    (p.curve.activity_le ht m j)

theorem common_le (m : ℕ → Bool) (j : ℕ) :
    ‖p.curve.activity m t j‖ ≤ size C L * ‖t‖ := by
  have h := (p.curve.path.patch.trial _ ht).scale
  exact (p.curve.activity_le ht m j).trans
    (mul_le_of_le_one_right (mul_nonneg p.cost.le (norm_nonneg _))
      (pow_le_one₀ h.rate_pos.le h.short))

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
