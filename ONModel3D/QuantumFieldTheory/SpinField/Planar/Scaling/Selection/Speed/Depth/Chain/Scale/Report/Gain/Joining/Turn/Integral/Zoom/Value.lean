module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Branch

/-! Dilation invariance of the ordered response on any sound input. The two diagrams have the same gate index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Slot (shrinkBy)
open Room (tag Proper)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {a b : Spacing} {n m : ℕ} {A B K : ℝ}

open Acceleration.Start.Transfer
variable {W : Values} (hi : Place.Invariant F W) {k : ℤ} (ha : a.val = F.period^k)
    (d : Vector F) (D : Dual F)

include hi ha

theorem terminal (hw : Room.Terminal F K (w,q)) :
    plain F W W d w q = plain F W W d (shrinkBy a w) (ball a q) := by
  rw [plain,plain]
  refine tsum_congr fun n => congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  have hu : Proper F w := ⟨hw.clear.legal,hw.clear.tuned⟩
  have hv : Proper F (shoot F i q n) := hw.limb i n
  have hj : Proper F (Flow.join w (shoot F i q n)) := hw.joined i n
  rw [connected,connected,limb,← Mark.scale_join,observed hi ha hj,observed hi ha hu,
    observed hi ha hv]

set_option maxHeartbeats 800000 in
theorem opened (hw : Room.Opens F K n (w,q)) :
    openValue F W d D n W w q = openValue F W d D n W (shrinkBy a w) (ball a q) := by
  induction n generalizing w with
  | zero =>
    rw [Room.Opens] at hw
    rw [openValue,openValue]
    exact terminal hi ha d hw
  | succ n ih =>
    rw [Room.Opens] at hw
    rw [openValue,openValue]
    by_cases hc : tag (w,q) ∈ F.blocked
    · rw [ite_eq_left hc] at hw
      rw [ite_eq_left hc,ite_eq_left ((blocked a F w q).mpr hc),drop a hc,
        ih hw.dropNext]
      refine congrArg (_ - ·) (sum_congr rfl fun i _ => congrArg (_ * ·) ?_)
      simp only [primary,secondary,closed a hc]
      by_cases ht : tag (w,q) ∈ F.interior
      · rw [ite_eq_left ht,ite_eq_left ((interior a hc).mpr ht),
          ih (hw.splitNext i.1 true ht),observed hi ha (hw.closed i.2 false)]
      rw [ite_eq_right ht,ite_eq_right (mt (interior a hc).mp ht),
        ih (hw.splitNext i.2 false ht),observed hi ha (hw.closed i.1 true)]
    rw [ite_eq_right hc] at hw
    rw [ite_eq_right hc,ite_eq_right (mt (blocked a F w q).mp hc)]
    exact terminal hi ha d hw

theorem value (L : Table.Map ℕ) (hw : Room.SoundAt F T K (w,q)) :
    localValue F T W W d D L w q =
      localValue F T W W d D L (shrinkBy a w) (ball a q) := by
  rw [localValue,localValue,touched]
  by_cases hc : F.touched (tag (w,q)) = 0
  · rw [ite_eq_left hc,ite_eq_left hc]
    exact opened hi ha d D (hw.untouched hc)
  rw [ite_eq_right hc,ite_eq_right hc,yielded,
    opened hi ha d D (hw.changed hc)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
