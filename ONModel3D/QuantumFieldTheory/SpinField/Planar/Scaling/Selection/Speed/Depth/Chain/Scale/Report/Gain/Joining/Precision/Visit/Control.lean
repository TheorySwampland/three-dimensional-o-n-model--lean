module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Real

/-! Read the real orbit transition at every normalized input from the original jet control. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset Reference Critical
open Slot (Mass)
open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Report (Step vacuum)
open Letter.Period.Magnetic.Recovery
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical
variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ : ℝ} {m : ℕ} {θ : Wide}
    {S : Step F u Δ σ m A Θ} {K : Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A} {o : F.Tables}
    {Y : A → Mass F u} {X : Table.Map F.Tone → A → Mass F u}
    (ht : S.η = θ)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    {n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {y : (ι → ℝ) → Table.Map F.Tone}

include ht in
theorem controlled (C : Full.Step.Control S K ρ hn ψ o y) (hz : ∀ i, constantCoeff (Z i) = 0) :
    Advances S θ S.protect S.region.small o K (Orbit.project ρ) := by
  subst θ
  intro Y hs hp a W hW
  exact C.real_step hz Y ⟨hs,hp⟩ W hW a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
