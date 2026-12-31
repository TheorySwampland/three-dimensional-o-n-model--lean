module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Price
import Mathlib.Tactic.Ring

/-! Physical derivative estimate at an off-grid point.
The velocity on the stress annulus is solenoidal and has
unit coordinate value throughout the inner ball. -/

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
open Insertion (Frame)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Peak.Wall (terminal)
open Real (exp log)
open Selection.Speed (error)
variable {F : Frame} {ξ K t : ℝ} {V : ℝ → Raw}

def translation (F : Frame) (n : ℕ) (i : Fin 3) (U : Raw) :=
  (ratio (spacing F.t) n)⁻¹ • (stream i).read n U

theorem sensor_reading (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ {F : Frame} {V : ℝ → Raw} {ξ K v : ℝ} {r : ℕ} {x : Point 2},
      let n := terminal v
      let q := ratio (spacing F.t) n
      F.ν = ν → TestedTranslation ν hν V ξ K F.t →
      |v-F.t| ≤ F.t^ξ/2 → 0 < n → 16*n ≤ r → q ≤ 1 → 0 < F.ρ → F.ρ ≤ 1 →
      F.ρ + ‖x-halfStep (spacing F.t)‖ ≤ q/16384 → ∀ i : Fin 3,
      prediction (derivative F x i - translation F n i (V F.t) * F.point x) r ≤
        C * F.ρ⁻¹^11 * error ξ F.t^K := by
  obtain ⟨L,hL,hl⟩ := multiplier_bound hν
  have hp := densityPrice_nonneg
  refine ⟨L*(1+densityPrice),by positivity,?_⟩
  intro F V ξ K v r x n q he ht hv hn hr hq hρ hu hx i
  let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
  have hm := multiplier_pos F z n
  have hf := ht i v hv hr (density_compact hρ (spacing F.t) n x) (near_density hρ hx) 0
  rw [translation,offset_eq hρ z,prediction_smul,abs_of_pos hm]
  have hd : windowCost i (density hρ (spacing F.t) n x) ≤
      F.ρ⁻¹^11 * (1+densityPrice) :=
    (density_price hρ hu hq hx i).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (by positivity))
  have ha := Selection.Speed.error_pos ξ F.t
  exact (mul_le_mul (hl he hn hq)
    (hf.trans (mul_le_mul_of_nonneg_right hd (by positivity))) (prediction_nonneg ..)
    hL.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
