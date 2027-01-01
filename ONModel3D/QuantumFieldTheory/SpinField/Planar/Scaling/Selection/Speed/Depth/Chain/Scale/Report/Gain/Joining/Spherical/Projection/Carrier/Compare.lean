module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common readout of the ordinary low response suffices to
control all the absolute-coordinate pieces of an actual step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Tower QFTInfra.Foundation
variable {b : ℕ} {γ c K : ℝ} (f : Tower.Kernel E U b γ c C)
    {z : Point 2}

theorem lower (hz : ‖z‖ ≤ c) (x : U) : ‖f.L x‖ ≤ 2 * ‖f.q (f.T z (f.s x))‖ := by
  have he := (1-f.q.comp (f.w z).A).le_of_opNorm_le (f.close z hz) (f.L x)
  change ‖f.L x - f.q ((f.w z).A (f.L x))‖ ≤ 1/2*‖f.L x‖ at he
  rw [(f.w z).low]
  linarith only [he,norm_le_norm_sub_add (f.L x) (f.q ((f.w z).A (f.L x)))]

variable {R : State E G →L[ℝ] State E G} {C₀ : ℝ}

theorem price (h₀ : 0 ≤ C₀) (hk : 4*C₀ ≤ K)
    (hz : ‖z‖ ≤ c) (hR : ∀ x, ‖R (pure (f.s x))‖ ≤ C₀ * ‖f.L x‖)
    (x : U) :
    ‖R (pure (f.s x))‖ ≤ K/2*‖coordinate f.q (lift G (f.T z) (pure (f.s x)))‖ := by
  change _ ≤ K/2*‖f.q (f.T z (f.s x))‖
  refine (hR x).trans ((mul_le_mul_of_nonneg_left (lower f hz x) h₀).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hk (norm_nonneg (f.q (f.T z (f.s x))))]

theorem exact_coordinate (hR : ∀ x, (R (pure (f.s x))).1.1 = f.T z (f.s x)) (x : U) :
    coordinate f.q (R (pure (f.s x))) =
      coordinate f.q (lift G (f.T z) (pure (f.s x))) :=
  congrArg f.q (hR x)

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
