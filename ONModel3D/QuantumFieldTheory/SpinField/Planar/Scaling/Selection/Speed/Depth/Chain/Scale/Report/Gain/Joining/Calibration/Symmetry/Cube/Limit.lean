module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Observed

/-! Nearby attraction uses only the original stationary contraction
and its real Letter.Period.Magnetic.Recovery.Local.Start.seed. No choice of representative for the analytic fixed
point is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Filter
open Recovery.Letter
open Restart.Symmetry (Group3 bits)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery

open Letter.Packet.Field.Symmetry (Compatible)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Eliminate (low)
open scoped Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u γ Δ σ a p d : ℝ} {m : ℕ} {η : Wide}
    {S : Report.Step F u Δ σ m A Θ} {ρ : Group3 →* Equiv.Perm A}
    {U : Table.Map F.Tone → A → Mass F u}
    {Y Z : A → Mass F u} {P : (A → Mass F u) →L[ℝ] A → Mass F u}

theorem attraction (hu : S.Branch P Y U) (hs : Stationary.Stable S P Y Z U) :
    ∀ᶠ x in 𝓝 S.op.base, Tendsto (fun n => (S.action P x)^[n] Z) atTop (𝓝 (U x)) := by
  obtain ⟨s,ε,hc,_,hz,hy⟩ := hs
  exact hc.nearby_orbit hy (S.analytic_action P) hu.1.continuousAt
    (continuousAt_const (y := Z)) hu.2.1 (Iterate.limit hc hz hy hu.2.1.self_of_nhds)

variable [Nonempty A] (h : Room F u η γ) (c : Slot.Placement F u) (a : ℝ)
    {S₀ : Report.Step F u Δ σ m (A × Tag.Bits) Θ}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {U₀ : Table.Map F.Tone → A × Tag.Bits → Mass F u}
    {Y₀ : A × Tag.Bits → Mass F u}

theorem fixed_along (he : S₀.η = η)
    (hu : S₀.Branch (Initial.Orbit.project (bits ρ)) Y₀ U₀)
    (hs : Stationary.Stable S₀ (Initial.Orbit.project (bits ρ)) Y₀ (Letter.Period.Magnetic.Recovery.Local.Start.initial h c a Δ) U₀)
    (hk : S₀.weights.Realizes K S₀.mark S₀.r) (hb : Compatible (bits ρ) K)
    (hc : 1 < S₀.clearance) (hm : S₀.mark = Tag.mark) (o : F.Tables) :
    ∀ᶠ x in 𝓝 S₀.op.base,
      let v := F.put o η.width x
      Initial.Place.Invariant F (Flow.value F.cost F.period_pos v η.width) →
      Preserves F (Flow.value F.cost F.period_pos v η.width) →
      (∀ V, Mark.Orbit.project (Report.colors S₀.mark V) = Report.colors S₀.mark V →
        Gap.Release.Colors h v S₀ x V) → Fixed (bits ρ) h v (U₀ x) := by
  subst η
  filter_upwards [attraction hu hs] with x hx v hi hp hr
  refine limit_fixed S₀ hi hp hk hb hc ?_ (normalized_seed h c ρ a Δ) ?_ hx
  · intro V hv
    apply hr
    rw [hm,← Initial.Orbit.colors_project ρ,hv.2]
  intro g k
  have hg := congrFun (fixed_seed h c ρ a Δ g) k
  rw [letter_apply] at hg
  rw [hg]
  exact Same.refl _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
