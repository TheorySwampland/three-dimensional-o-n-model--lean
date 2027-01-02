module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw.Law

/-! Read the corrected scalar table under the finite signed action using only the printed kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw

open Network Network.Flow Mark
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical.Interaction (Kernel)
open Network.Flow.Grade (law)
open Spherical.Moment (Exchangeable Signed)

variable {κ : Type} [Fintype κ] {F : Frame κ} {a γ u : ℝ} {η : Wide}
    {h : Slot.Room F u η γ} {o : F.Tables} {x : Table.Map F.Tone}
    {K : Kernel 2} {δ : ℝ} {Q : FieldLaw 2}

theorem preserves (t : High.Interpret.Stamp h a o x)
    (hc : Coherent t.b) (hi : Orbit.Invariant t.b ℝ) (ht : t.L = Network.Flow.Grade.law K δ)
    (hx : Exchangeable K) (hc₀ : Critical.Interaction.Conformal K δ) (hs : Signed K) :
    Preserves F (Flow.value F.cost F.period_pos (F.put o η.width x) η.width) := by
  rw [t.reads]
  intro g w hw hu
  have hv : Similar t.L := by rw [ht]; exact Grade.Raw.law_similar hx hc₀
  have hg : ∀ y, t.L (spatial g.1 y) = t.L y := by rw [ht]; exact law_turn _ hx hc₀
  have hk : Keeps t.L g.2 := by rw [ht]; exact law_keeps hx hs _
  have he : count (family g w).2 = count w.2 :=
    Finset.sum_congr rfl fun i _ => marks g (w.2 i)
  rw [High.weight,High.weight,he,
    printed_turn g h.fit t.ends t.dual hv hc hg hw hi hk t.printed hu,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw
end
