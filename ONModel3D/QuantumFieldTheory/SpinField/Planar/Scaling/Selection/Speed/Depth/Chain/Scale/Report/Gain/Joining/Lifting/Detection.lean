module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Dynamics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Neighborhood
import Mathlib.Tactic.Positivity

/-! Uniform power control at the center and the full hierarchy of
spatial estimates give a single detected limit, with its measured
one-step law identified at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

variable [FiniteDimensional ℝ F] {a N : ℕ} {B C : ℝ}
    {f : Frame (base v) F} {u : f.Coordinates a N C}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : F ≃ₗ[ℝ] G}

theorem Match.center (h : Match u) (he : Outer v) (hs : Intertwines h)
    (hC : 0 ≤ C) (hL : Change.Chart L B) (h₀ : Change.Rate L f.shift 0)
    (hg : ∀ k ≥ (2:ℕ), ∃ c > (0:ℝ), ∃ P > (0:ℝ), ∃ e ≥ (0:ℝ), f.Crude (4*k) c P e)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : u.Updates ∧ f.Detected := by
  obtain ⟨c,hc,P,_,e,_,hb⟩ := hg 2 le_rfl
  have ht := h.updates hs hC hc (by decide : 2 ≤ 4*2) hb hν hS hp hQ
  let R := max (‖Change.linear f.shift‖+1) (B^2)
  have h₁ : ‖Change.linear f.shift‖+1 ≤ R := le_max_left _ _
  have h₂ : B^2 ≤ R := le_max_right _ _
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h₁
  exact ⟨ht,h.detected he ht hR (fun z => (Change.forward _ z).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (fun n z => (hL.bounded h₀ n z).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) hg hν hS hp hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
