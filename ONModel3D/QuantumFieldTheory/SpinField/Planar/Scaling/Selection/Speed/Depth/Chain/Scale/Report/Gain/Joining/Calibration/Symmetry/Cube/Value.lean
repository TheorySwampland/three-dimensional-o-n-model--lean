module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp

/-! Turning the old marks contributes no additional sign or
normalization at a corrected real table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical.Interaction (Kernel OrthogonalLaw)
open Network.Flow.Grade (law law_similar law_keeps)

variable {κ : Type} [Fintype κ] {F : Frame κ} {a γ u : ℝ} {η : Wide}
    {h : Slot.Room F u η γ} {o : F.Tables} {x : Table.Map F.Tone}
    {K : Kernel 2} {δ : ℝ} {Q : FieldLaw 2}

def Preserves (F : Frame κ) (V : Family → ℝ) :=
  ∀ (g : Group3) (w : Family), Legal F.protect F.ratio.val w.2 → F.Tuned w →
    V w = Orbit.polarity g.2 w * V (family g w)

theorem preserves (t : High.Interpret.Stamp h a o x)
    (hc : Coherent t.b) (hi : Orbit.Invariant t.b ℝ) (ht : t.L = Network.Flow.Grade.law K δ)
    (hs : Spherical.Data Q K δ) (ho : OrthogonalLaw Q) :
    Preserves F (Flow.value F.cost F.period_pos (F.put o η.width x) η.width) := by
  rw [t.reads]
  intro g w hw hu
  have hv : Similar t.L := by rw [ht]; exact law_similar hs.conformal
  have hg : ∀ y, t.L (spatial g.1 y) = t.L y := by rw [ht]; exact law_turn _ hs.conformal
  have hk : Keeps t.L g.2 := by rw [ht]; exact law_keeps hs ho _
  have he : count (family g w).2 = count w.2 :=
    Finset.sum_congr rfl fun i _ => marks g (w.2 i)
  rw [High.weight,High.weight,he,
    printed_turn g h.fit t.ends t.dual hv hc hg hw hi hk t.printed hu,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
