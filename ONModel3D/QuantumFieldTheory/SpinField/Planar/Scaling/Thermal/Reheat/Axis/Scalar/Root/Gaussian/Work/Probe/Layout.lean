module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Rotation.Control

/-! A common rotation layout for a thermal word with a bounded field multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets)
open Chain.Marked (Fits height ordinaryPlan cutoff span radial localChannel)
open Chain.Variation (Layout ModestAt)
open Detect.Mesh.Chain.Marked (Setting Prepared height_bound)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open Equator.Trace.Source.Local.Report.External (channel susceptibility_eq Positioned)

variable {β : ℝ}
variable {ν : Grid.Law} {n : ℕ} {h : ℝ}

theorem setting {W : Grid.Window} {k L : ℕ} {D A : ℝ} {z : Spacing → Spacing}
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) (hh : 0 < h) (hu : 128 * h ≤ 1)
    (hA : h ^ 2 * A ≤ 1) (hb : (z (mesh n)).val ^ 2 ≤ A * (varianceUnit ν hg (mesh n)).val ^ 2)
    (he : 1 ≤ h * Real.exp L)
    (hs : Detect.Mesh.Chain.Report.Schedule β ν W k (n * h) D L)
    (ho : ModestAt W k L) (hr : Chain.Report.floorCost radial 4 ≤ L)
    (hr' : ModestAt radial 4 L) :
    Setting β ν W z k n h D L := by
  refine ⟨hn, hh, by linarith only [hu], he, hs, ho, hr, hr', height_bound hs.control.free hn hh hu hA ?_⟩
  refine (mul_le_mul_of_nonneg_right hb (hs.control.free.boxSum_pos _).le).trans_eq ?_
  rw [mul_assoc, susceptibility_eq hg hn]

variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {n m L : ℕ}
    {h D : ℝ} {N : Nets} {b : Bool} {w : Nets.Sample} {Q : ℝ}
    {x : Fin m → Point 2}

variable (s : Setting β ν W z N.k n h D L)

def layout (b : Bool) (w : Nets.Sample) (Q : ℝ) (x : Fin m → Point 2) :
    Layout (Grid.Net.Index N.k Q ⊕ Fin m) where
  entry u := Sum.elim (fun i : Grid.Net.Index N.k Q => localChannel N b w n i.val u.2)
    (fun i => channel ν z n h (x i) u.2) u.1
  template u := Sum.elim (fun _ => none) (fun _ => some (radial, 4)) u.1
  length u := by
    rcases u with ⟨i|i, d⟩
    · exact N.length_pos b
    · exact Chain.Marked.span_pos s.lattice s.fraction

include s

theorem fits {y : Point 2} (hy : Interaction.radius y ≤ Real.exp L / 32) (d : Fin 2) :
    Fits (channel ν z n h y d) (n * h) L 0 := by
  have he := s.external_fits hy 0
  exact ⟨he.lower, he.upper, he.height, he.position⟩

theorem margin {y : Point 2} (hy : Interaction.radius y ≤ Real.exp L / 32) (d : Fin 2) :
    ‖(n : ℝ) • y‖ + span n h / 2 < cutoff n L := by
  have he := s.probe_room.fits_box (fits s hy d) (by decide)
  simpa only [Chain.Variation.Plan.center, Chain.Marked.probePlan, channel,
    Chain.Marked.external, zero_add] using he

theorem prepared (hℓ : N.length b = n * h) (hp : Positioned N b w n L Q x) :
    Prepared β (layout s b w Q x) (ordinaryPlan ν W N.k n L) (n * h) D L 0 where
  base := s.ordinary_room
  room u := by
    rcases u with ⟨i|i, d⟩
    · exact s.ordinary_room
    · exact s.probe_room
  fits u := by
    rcases u with ⟨i|i, d⟩
    · exact s.local_fits hℓ (hp.1 i) d
    · exact fits s (hp.2 i) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External
end
