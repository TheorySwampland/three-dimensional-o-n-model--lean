module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Direct

/-! Recover the occupied child row when the nearest exterior items
are ordinary letters from this very parent scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone)
open Initial (Tested)
open Slot (Local Mass point Room)
open Support (Fiber Space)
open Gap.Broad (Buffer)
open Cluster (Scheme)
open Symmetry.Cube (probe delayed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ t γ : ℝ} {n m : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (w : Fiber F (r*(1/2+δ)) r {address z i})

variable (h : Room F u η γ) (o : F.Tables)
    (b : Buffer F m u (Length.width F δ) t)
    {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hO hi in
theorem location (hz : i ∈ zone m t) (x : ↥(zone m t) → Local F u) :
    b.test i η h.fit.one (probe h o (delayed F (l.index+1) O))
      (update (point η ∘ x) ⟨i,hz⟩ (point η (l.up.atom (Bundle.recenter (address z i) w)))) =
    view h o g.room z O r
      (assembly g l η z (zone m t) i (point η ∘ x ∘ digit z (zone m t) i) (Support.point η w)) := by
  let y := update x ⟨i,hz⟩ (l.up.atom (Bundle.recenter (address z i) w))
  have he : update (point η ∘ x) ⟨i,hz⟩ (point η (l.up.atom (Bundle.recenter (address z i) w))) =
      fun j => point η (y j) := by
    funext j
    by_cases hj : j = ⟨i,hz⟩ <;> simp [hj,y]
  rw [he,assembly_point,view_point]
  change probe h o _ (b.build i η h.fit.one (fun j => point η (y j))) = _
  have h₀ : Buffer.allowed (v := Length.width F δ) i y := permitted l z (zone m t) i w hz x
  rw [b.point_build,ite_eq_left h₀,
    ← delay l h o hi hO,Gap.Fan.outer,ContinuousLinearMap.comp_apply,← shrink l h g.room,
    narrow,Zoom.move_point,widen_point]
  exact Narrow.permutes h o hi hO g.room _ _ (joined g l z i w b hz x).symm

include hO hi in
set_option maxHeartbeats 800000 in
theorem direct (hz : i ∈ zone m t) (W : ↥(zone m t) → Mass F u)
    (M : Space F (r*(1/2+δ)) r {address z i}) :
    b.test i η h.fit.one (probe h o (delayed F (l.index+1) O))
      (update W ⟨i,hz⟩ (l.up.move η g.protect (g.room.trans_lt g.small) (Bundle.home (address z i) M))) =
    view h o g.room z O r (assembly g l η z (zone m t) i (W ∘ digit z (zone m t) i) M) := by
  let T := probe h o (delayed F (l.index+1) O)
  let P := b.test i η h.fit.one T
  have ht : Tested T := ⟨_,fun _ => rfl⟩
  have hp := b.tested (η := η) i h.fit.one ht
  have hv := view_tested (r := r) h o g.room z O
  refine verify η z (zone m t) i hz _ hp (tested_idle g l η z _ i hv M) (fun x => ?_) W
  let Q := P.toContinuousLinearMap (point η ∘ x) ⟨i,hz⟩
  have hQ : Tested Q := hp (point η ∘ x) ⟨i,hz⟩
  let Z := Q.comp (l.up.move η g.protect (g.room.trans_lt g.small))
  have hZ : Tested Z := l.up.tested η g.protect (g.room.trans_lt g.small) hQ
  have hM : Tested (Z.comp (Bundle.home (r := r) (address z i))) := Turn.tested_reindex _ _ hZ
  refine congrFun (on_points η hM
    (tested_active g l η z _ i hv (point η ∘ x ∘ digit z (zone m t) i)) ?_) M
  intro w
  rw [ContinuousLinearMap.comp_apply,Bundle.home_point]
  rw [show Z = Q.comp (l.up.move η g.protect (g.room.trans_lt g.small)) from rfl,
    ContinuousLinearMap.comp_apply,Zoom.move_point]
  exact location g l z i w h o b hO hi hz x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow
end
