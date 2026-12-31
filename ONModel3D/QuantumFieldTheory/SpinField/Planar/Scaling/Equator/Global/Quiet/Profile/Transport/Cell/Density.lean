module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Cell
import Mathlib.Tactic.Linarith

/-! Pull the physical density back to the short mesh. The
half-step shift is a translation prior to differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}

open Insertion (kernel kernel_smooth kernel_compact kernel_zero)
variable {ρ : ℝ}

theorem pull_support (hρ : 0 < ρ) (a : Spacing) (n : ℕ) (x : Point 2) :
    tsupport (pull a n x (kernel ρ)) ⊆
      Metric.closedBall 0 ((ρ + ‖x-halfStep a‖) / ratio a n) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  have he : ‖x - (ratio a n • y + halfStep a)‖ < ρ :=
    lt_of_not_ge fun h => hy (kernel_zero hρ h)
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀' (ratio_pos ..),
    ← Real.norm_of_nonneg (ratio_pos a n).le,← norm_smul]
  have ht := norm_sub_le (x-halfStep a) (x - (ratio a n • y + halfStep a))
  rw [show x-halfStep a-(x-(ratio a n • y+halfStep a)) = ratio a n • y by abel] at ht
  linarith only [ht,he]

theorem pull_compact (hρ : 0 < ρ) (a : Spacing) (n : ℕ) (x : Point 2) :
    HasCompactSupport (pull a n x (kernel ρ)) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (pull_support hρ a n x)

def density (hρ : 0 < ρ) (a : Spacing) (n : ℕ) (x : Point 2) : RealTest :=
  (pull_compact hρ a n x).toSchwartzMap ((kernel_smooth ρ).comp
    (show ContDiff ℝ ∞ (fun y : Point 2 => x - (ratio a n • y + halfStep a)) by fun_prop))

theorem density_compact (hρ : 0 < ρ) (a : Spacing) (n : ℕ) (x : Point 2) :
    HasCompactSupport ⇑(density hρ a n x) := pull_compact hρ a n x

theorem near_density (hρ : 0 < ρ) (hx : ρ + ‖x-halfStep a‖ ≤ ratio a n / 16384) :
    Near (density hρ a n x) := by
  intro y hy
  have he := pull_support hρ a n x hy
  rw [Metric.mem_closedBall,dist_zero_right] at he
  exact he.trans ((div_le_iff₀ (ratio_pos ..)).mpr (by linarith))

theorem density_axis (hρ : 0 < ρ) (a : Spacing) (n : ℕ) (x : Point 2) (i : Fin 3) :
    ⇑(axisDerivative i (density hρ a n x)) =
      pull a n x (fun y => -(ratio a n) * partialKernel ρ i y) := by
  funext y
  let G := fun y : Point 2 => x - (ratio a n • y + halfStep a)
  have ht := (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (ratio a n)).add_const (halfStep a)).const_sub x
  have hd := ((kernel_smooth ρ).differentiable (by simp) (G y)).hasFDerivAt.comp y ht
  change fderiv ℝ (kernel ρ ∘ G) y (Pi.single i 1) =
    -(ratio a n) * fderiv ℝ (kernel ρ) (G y) (Pi.single i 1)
  rw [hd.fderiv]
  change fderiv ℝ (kernel ρ) (G y) (-(ratio a n • (Pi.single i 1 : Point 2))) = _
  rw [map_neg,map_smul,smul_eq_mul,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
