module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! At the actual fixed branch the stationary row agrees with its uncompressed private channel in every exterior. -/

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

include ht in
theorem fixed_row (h : S.Branch (Orbit.project ρ) Y X)
    (ha : Advances S θ S.protect S.region.small o K (Orbit.project ρ)) :
    (∑ a, X S.op.base a = vacuum F u θ) ∧
      ∀ w, Exterior F u w → ∀ a,
        test θ o S.protect S.region.small w (X S.op.base a) =
        test θ o S.protect S.region.small w (Full.update S K (X S.op.base) a) := by
  subst θ
  obtain ⟨hs,hp⟩ := (Calibration.Stationary.total h).self_of_nhds
  refine ⟨hs,fun w hw a => ?_⟩
  have he := ha _ hs hp a w hw
  rw [h.2.1.self_of_nhds] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
