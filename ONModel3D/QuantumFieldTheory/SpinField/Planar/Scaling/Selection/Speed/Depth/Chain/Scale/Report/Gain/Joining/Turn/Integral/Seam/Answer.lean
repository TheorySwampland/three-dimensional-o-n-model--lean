module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Away
import Mathlib.Tactic.Ring

/-! The full normalized answer for a plain word in a fixed hull, including the empty word and the disconnected contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

theorem Covariance.answer (H : Covariance M W) (R : Rigid)
    (hw : Room.Housed F T w q) (hv : Room.Housed F T v q)
    (hp : Plain w) (hp' : Plain v)
    (he : (nodes w).image R.item = nodes v) (hq : R.sphere q = q) (k : Fin d) :
    M.answer.form W ((w,q),k) = polarity R.turn.2 w * M.answer.form W ((v,q),k) := by
  obtain ⟨e,_⟩ := enumerate R H.fit hw.proper.legal hv.proper.legal he
  have hl : w.1 = v.1 := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  by_cases hz : w.1 = 0
  · rw [zero_eq hz,zero_eq (hl.symm.trans hz)]
    have h₀ : polarity R.turn.2 vacant = 1 :=
      Finset.prod_of_isEmpty (ι := Fin 0) _
    rw [h₀,one_mul]
  have hv' : Room.Housed F T v (R.sphere q) := hq.symm ▸ hv
  have h₁ := H.bulk R hw hv' he hz (fun h => hz (hl.trans h)) k
  have h₂ := H.plain R hw.proper hv.proper hp hp' he q k
  have h₃ := H.away R hw.enclosure hv'.enclosure he k
  rw [hq] at h₁ h₂ h₃
  rw [answer_form M W H.ample,answer_form M W H.ample,h₁,h₂,h₃,
    H.value R hw.proper hv.proper he,plain_count hp,plain_count hp',hl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
