module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Data

/-! The central counterterm is the same for every allowed
cutoff translation. Recover the physical point readings needed
on each of the two outer edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

variable {m G : ℝ} {d : Point 2}

namespace Active

theorem translated (g : Active p E h x) (F : Frame) (hw : E ≤ w.f) (hd : ‖d‖ ≤ E) (r : ℝ) :
    let L := along p.t p.s h x p.u r
    let f := F.source (Single.window w d) L
    Cross.center F w.u (Carry.subtraction F w (shiftTime p.t p.s x)) f =
      F.insert w.u 0 f L := by
  intro L f
  have hp := (zero_lt_one.trans_le g.price.one).trans_le hw
  have hl : L 0 = shiftTime p.t p.s x := Carry.stationary p.pos g.width.1 g.pole _ _ _
  have he : f 0 = cut w.f 0 * gain F.ν F.t (exp (L 0)) := by
    unfold f
    rw [Frame.source,Single.window,zero_add,
      Equator.Quiet.Profile.Insertion.cut_one hp (hd.trans hw),
      Equator.Quiet.Profile.Insertion.cut_one hp (by simpa using hp.le)]
  have hf := Cross.centered F w.u f L
  rw [Frame.correction,Frame.position_zero,he,hl] at hf
  exact hf

theorem effect (g : Active p (exp m) h x) (hw : exp m ≤ w.f) (hd : ‖d‖ ≤ exp m)
    (hg : Separated F w p.s m G) (hy : 1 ≤ ‖y‖)
    (hk : 1 ≤ K) (hc : Controlled K) :
    |Adjustment.effect F w.u (Carry.subtraction F w (shiftTime p.t p.s x))
      (Single.window w d) (lengthLog p.t p.s x p.u) (Source.Lattice.direction p.t p.s h x p.u) y| ≤
        G*cost K (exp m) h := by
  have hp := hg _ g.time _ g.at_source.center d hd y hy _ (g.cost_ge hk) _ (g.test hk hc)
  refine le_trans (le_of_eq (congrArg abs ?_)) hp
  unfold Adjustment.effect Single.response
  dsimp only [Cross.remote]
  refine congrArg (fun f : ℝ → ℝ => deriv f 0) ?_
  funext r
  rw [← Spatial.length_eq p.t p.pos]
  exact congrArg (fun X => Source.Insertion.cov F
    (F.source (Single.window w d) (along p.t p.s h x p.u r)) X (F.point y))
    (g.translated F hw hd r)

theorem distant (g : Active p (exp m) h x)
    (hg : Separated F w p.s m G) (hy : 1 ≤ ‖y‖)
    (hk : 1 ≤ K) (hc : Controlled K) :
    |Carry.distant F w p.t p.s h x p.u y| ≤ G*cost K (exp m) h := by
  have hd : ‖(0:Point 2)‖ ≤ exp m := by simpa using (exp_pos m).le
  have hp := hg _ g.time _ g.at_source.center 0 hd y hy _ (g.cost_ge hk) _ (g.test hk hc)
  have hm : Single.window w 0 = cut w.f := by funext v; simp [Single.window]
  unfold Single.response at hp
  rw [← Spatial.length_eq p.t p.pos,hm] at hp
  exact hp

end Active

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
