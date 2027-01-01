module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FieldTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Limit

/-! Read the stationary branch at its actual center. The initial replacement rule suffices at this one point, without a moving family of physical samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference Filter
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Mass Room scale)
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant Substitute)
open Selection.Letter.Period.Magnetic.Report (colors Step)
open Selection.Letter.Period.Magnetic.Recovery.Full.Step (normalized_action)
open Selection.Letter.Packet.Field.Symmetry (Compatible)

open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Calibration.Symmetry
open Calibration.Gap.Release (Colors)
open scoped Classical Topology

namespace Price

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u γ Δ σ : ℝ} {m : ℕ} {η : Wide}
    {h : Room F u η γ} {o : F.Tables}
    {ρ : Group3 →* Equiv.Perm A}
local notation "B" => A × Recovery.Letter.Tag.Bits
local notation "E" => Mass F u

variable {S : Selection.Letter.Period.Magnetic.Report.Step F u Δ σ m (A × Recovery.Letter.Tag.Bits) Θ} {Y : (A × Recovery.Letter.Tag.Bits) → Mass F u}
    {U : Table.Map F.Tone → (A × Recovery.Letter.Tag.Bits) → Mass F u}

theorem base_colors (hr : Substitute h o S.op) (V : (A × Recovery.Letter.Tag.Bits) → Mass F u)
    (hv : Mark.Orbit.project (colors S.mark V) = colors S.mark V) :
    Calibration.Gap.Release.Colors (A := A × Recovery.Letter.Tag.Bits) (Θ := Θ) h o S S.op.base V := by
  intro a ha i O ho
  rw [S.combined_color _ _ ha]
  exact hr O ho _ hv i a

theorem base_fixed [Nonempty A] (c : Slot.Placement F u) (a : ℝ)
    {K : Reference.Channel (width m) (A × Recovery.Letter.Tag.Bits)}
    (he : S.η = η) (hu : S.Branch (Initial.Orbit.project (bits ρ)) Y U)
    (hs : Calibration.Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y
      (Selection.Letter.Period.Magnetic.Recovery.Local.Start.initial h c a Δ) U)
    (hk : S.weights.Realizes K S.mark S.r) (hb : Compatible (bits ρ) K)
    (hc : 1 < S.clearance) (hm : S.mark = Recovery.Letter.Tag.mark)
    (hv : S.op.base = F.slice o η.width)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Cube.Preserves F (Flow.value F.cost F.period_pos o η.width))
    (hr : Substitute h o S.op) :
    Cube.Fixed (bits ρ) h o (U S.op.base) ∧ Calibration.Gap.Release.Colors (A := A × Recovery.Letter.Tag.Bits) (Θ := Θ) h o S S.op.base (U S.op.base) := by
  have ht := (Cube.fixed_along h c a he hu hs hk hb hc hm o).self_of_nhds
  have heq : F.put o η.width S.op.base = o := by rw [hv,F.put_slice]
  simp only [heq] at ht
  have ht' : Initial.Orbit.project (bits ρ) (U S.op.base) = U S.op.base := by
    have h₀ := (normalized_action S (bits ρ) S.op.base (U S.op.base)).2
    rwa [hu.2.1.self_of_nhds] at h₀
  refine ⟨ht hi hp (base_colors hr),base_colors hr _ ?_⟩
  rw [hm,← Initial.Orbit.colors_project ρ,ht']

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
