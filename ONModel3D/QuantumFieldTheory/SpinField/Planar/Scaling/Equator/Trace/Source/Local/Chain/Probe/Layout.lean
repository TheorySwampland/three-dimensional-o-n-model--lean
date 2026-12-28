module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Unit

/-! A common physical rotation layout, including both colors of all
external signals. The size bound concerns each position separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets)
open Chain.Marked (Prepared Setting Fits ordinaryPlan cutoff span radial localChannel)
open Chain.Variation (Layout)

def table (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window)
    (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h Q : ℝ) {m : ℕ}
    (x : Fin m → Point 2) :=
  extend (Response.Root.ordinary N b w W ν n h Q) z (mesh n) h x

variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {n m L : ℕ}
    {h D : ℝ} {N : Nets} {b : Bool} {w : Nets.Sample} {Q : ℝ}
    {x : Fin m → Point 2}

def Positioned (N : Nets) (b : Bool) (w : Nets.Sample) (n L : ℕ)
    (Q : ℝ) (x : Fin m → Point 2) :=
  (∀ i : Grid.Net.Index N.k Q,
    Interaction.radius ((mesh n).val • N.point w (b,i.val)) ≤ Real.exp L / 32) ∧
    ∀ i, Interaction.radius (x i) ≤ Real.exp L / 32

variable (s : Setting ν W z N.k n h D L)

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
    Prepared (layout s b w Q x) (ordinaryPlan ν W N.k n L) (n * h) D L 0 where
  base := s.ordinary_room
  room u := by
    rcases u with ⟨i|i, d⟩
    · exact s.ordinary_room
    · exact s.probe_room
  fits u := by
    rcases u with ⟨i|i, d⟩
    · exact s.local_fits hℓ (hp.1 i) d
    · exact fits s (hp.2 i) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
