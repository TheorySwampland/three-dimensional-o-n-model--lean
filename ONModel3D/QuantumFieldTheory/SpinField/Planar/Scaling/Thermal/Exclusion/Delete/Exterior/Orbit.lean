module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Inverted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Common

/-! Construct the exterior axis by measuring the conjugate orbit on
the lattice. Its one-step evolution follows by applying the critical
Gibbs transition to that same family of measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    [CompleteSpace P.E] {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}

variable {S : Motion P} {v : P.E} {C : Frame P l}

theorem Motion.forward [l.NeBot] (hn : Tendsto N l atTop)
    (h : PointField C (S.orbit d (S.J v)) d K)
    (hh : ∀ z : P.E, ∀ k : ι → ℕ, Tendsto (fun i => (k i:ℝ)/N i) l (𝓝 1) →
      Detection.Mixing.Advances C C k z (S.H z)) :
    S.Forward d v :=
  fun _ ha => h.step hn S.H hh ha

theorem Motion.Forward.axis (h : S.Forward d v)
    (hb : 8 < b) (hB : 0 < B)
    (ht : ∀ s > (0:ℝ), Tested C (S.terminal (b*s)) (fun i => ⌊s*N i⌋₊)
      (fun i => ⌊b*s*N i⌋₊) B) :
    Axis C S.terminal (S.orbit d v) N d b B :=
  ⟨hb,hB,h.curve,fun _ => S.terminal_injective,ht⟩

theorem Motion.exterior {C : Frame P (u : Filter ι)}
    {J : Family N Detection.Positive.Axial.width} (ht : Current.BoundedTwist)
    (hn : Tendsto N ↑u atTop) (h : PointField C (S.orbit d v) d K)
    (h' : PointField C (S.orbit d (S.J v)) d J)
    (hh : ∀ z : P.E, ∀ k : ι → ℕ, Tendsto (fun i => (k i:ℝ)/N i) ↑u (𝓝 1) →
      Detection.Mixing.Advances C C k z (S.H z))
    (hb : 8 < b) (hB : 0 < B)
    (hw : ∀ s > (0:ℝ), Tested C (S.terminal (b*s)) (fun i => ⌊s*N i⌋₊)
      (fun i => ⌊b*s*N i⌋₊) B) :
    Compare ↑u atTop N (shifted N K d) d ∧ ∃ D L : ℝ, Decay ↑u atTop N (shifted N K d) d D L := by
  have ha := (forward hn h' hh).axis hb hB hw
  exact ⟨ha.compare h ht hn,ha.decay h ht hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
