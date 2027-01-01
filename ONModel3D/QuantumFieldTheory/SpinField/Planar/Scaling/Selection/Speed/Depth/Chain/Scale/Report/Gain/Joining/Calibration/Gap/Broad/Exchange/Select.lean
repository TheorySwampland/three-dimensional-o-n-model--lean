module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Plan

/-! Select the averaged correction with exact covariance on symmetric sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Gap.Physical (Block)
open Symmetry
open Symmetry.Cube (action action_norm fixed_output Preserves)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u v γ t C J : ℝ} {η : Wide} {m : ℕ}
    {β : Group3 →* Equiv.Perm A}
    {b : Buffer F m u v t} {h : Room F u η γ} {o : F.Tables}
    {U : A → Mass F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}

structure Selected (β : Group3 →* Equiv.Perm A) (y : Solution b h o U hc J C) : Prop where
  correction : ∀ p V, Symmetry.Fixed β action (based p V) → Equivariant β (y.edit.change p V)
  fixed : ∀ V, Symmetry.Fixed β action V → ∀ g, letter β action g (y.output V) = y.output V

theorem select (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    (hf : Symmetry.Spatial.Strong β η U) (hk : Carrier.Tier.Respects β K)
    (y : Solution b h o U hc J C) :
    ∃ z : Solution b h o U hc J C, Selected β z := by
  obtain ⟨z,he,hz⟩ := plan β action action_norm (equivariant_rule hc hk) (closed b h o hi hp hf) y
  refine ⟨z,hz,fun V hv g => ?_⟩
  rw [he]
  exact fixed_output _ hv g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
