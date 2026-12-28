module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Capture

/-!
# Boundedness after flux exclusion of the pole readings

For a punctured harmonic response bounded by the inverse b-th power,
where b is below four, the only possible singular terms have orders
three, two, and one. The last of these has a scalar angular profile.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric
open StatisticalMechanics.PhaseDiagram.Decay
open OrderedPhase.Newton (laplacian slope continuous_laplacian compact_laplacian)

variable {f : Space → ℝ} {R r s : ℝ} {x y : Space}

variable {b : ℝ}

theorem Growth.representation (h : Growth f R b) :
    Representation f (edge f R) (R/2) (fun r z => (4*Real.pi)⁻¹ * shell f r z) := by
  have hp : 0 < (4*Real.pi)⁻¹ := by positivity
  refine ⟨half_pos h.pos,?_,h.source.scale _,fun y hy hy' =>
    h.inner_limit hy (hy'.trans (half_lt_self h.pos))⟩
  have h0 : 0 ≤ ∫ x, |shell f R x| := integral_nonneg fun _ => abs_nonneg _
  have hr := h.pos
  refine ⟨(4*Real.pi)⁻¹ * ((∫ x, |shell f R x|) * (R/2)⁻¹),by positivity,fun y _ hy => ?_⟩
  rw [edge,abs_neg,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (h.bound_outer hy) hp.le

theorem Growth.expansion (h : Growth f R b) :
    Expansion f (edge f R) (R/2) := h.representation.expand

theorem Growth.bounded (h : Growth f R b) (hs : Silent f) : Bounded f (R/2) :=
  h.expansion.bounded h.representation.regular (half_pos h.pos) hs

theorem Growth.small (h : Growth f R b) (hs : Silent f) :
    SmallAt (fun x => |f x|) 0 :=
  (h.bounded hs).small (half_pos h.pos)

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
