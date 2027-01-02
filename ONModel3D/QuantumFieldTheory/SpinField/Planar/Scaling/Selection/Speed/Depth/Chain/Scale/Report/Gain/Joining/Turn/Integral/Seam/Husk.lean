module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Layer

/-! Each scalar husk and its integrated density have the same signed transformation at a displaced point. -/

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

namespace Covariance

variable (H : Covariance M W) (R : Rigid)
    (hw : Room.ClearAt F w q) (hv : Room.ClearAt F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)

include H hw hv he

theorem husks (c : Fin 2) :
    (F.husks T M.zeroth M.zeroth_weight).form W (w,q,c) =
      polarity R.turn.2 w * R.turn.2.sign c *
        (F.husks T M.zeroth M.zeroth_weight).form W (v,R.sphere q,R.turn.2.perm c) := by
  unfold Frame.husks
  refine Tally.count _ _ ?_ ?_ _ ?_
  · exact fun n => Weight.trim_eq (H.ample.husk_price w q c n)
  · exact fun n => Weight.trim_eq (H.ample.husk_price v (R.sphere q) (R.turn.2.perm c) n)
  intro n
  rw [← husk_sign F T R.turn w q c n]
  exact H.value R (H.ample.margins.husk_proper H.fit hw c n)
    (H.ample.margins.husk_proper H.fit hv (R.turn.2.perm c) n)
    (husk_move R F T he q c n)

theorem halo (c : Fin 2) (p : Fin d) :
    (F.halo T M.density M.density_weight M.zeroth M.zeroth_weight).form W ((w,q,c),p) =
      polarity R.turn.2 w * R.turn.2.sign c *
        (F.halo T M.density M.density_weight M.zeroth M.zeroth_weight).form W
          ((v,R.sphere q,R.turn.2.perm c),p) := by
  apply Tally.halo M.density M.density_weight H.ample M.zeroth M.zeroth_weight
  intro n
  have h₀ : (F.husk T ((w,q,c),n)).1 ≠ 0 := Nat.succ_ne_zero _
  have hn := husk_move R F T he q c n
  have h₁ := H.ample.halo H.fit H.placement hw c n
  have h₂ := H.ample.halo H.fit H.placement hv (R.turn.2.perm c) n
  rw [← husk_sign F T R.turn w q c n]
  refine Sphere.transfer M.density M.density_weight (F.husk T) (F.measurable_husk T)
    (F.shells T) (F.measurableSet_shells T) (F.husk T) (F.measurable_husk T)
    (F.husk T) (F.measurable_husk T) (F.husk T) (F.measurable_husk T)
    (a := ((w,q,c),n)) (b := ((v,R.sphere q,R.turn.2.perm c),n))
    p R h₀ hn h₁ h₂ (shell R F T w v q c n) ?_ (fun y hy =>
      H.density R h₁.proper h₂.proper hn y hy p)
  intro y hy
  rw [H.ample.margins.husk_eq]
  exact (H.ample.margins.contact H.fit hy).avoids H.fit hw n c

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
