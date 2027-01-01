module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Restore

/-! Evaluate the physical packet at atomic labels, including the
outer rescaling after reading the uncompressed block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone)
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

theorem assembly_point (x : ↥S → Local F u) :
    assembly g l η z S i (point η ∘ x ∘ digit z S i) (Support.point η w) =
      Support.point η (material g l z S i w x) := by
  have hb : blankRow g l η z S i (point η ∘ x ∘ digit z S i) = Support.point η (idleAtom g l z S i x) := by
    simp only [blankRow,comp_apply,Turn.single_point]
    exact Support.Layout.product_point _ _ _ _ _
  rw [assembly,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,hb,deposit,
    Start.includeCell_point,attach_point,stage_point]
  rfl

variable (h : Room F u η γ) (o : F.Tables)
    (b : Buffer F m u (Length.width F δ) t)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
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
    ← delay h o _ hO hi,Gap.Fan.outer,ContinuousLinearMap.comp_apply,← shrink l h g.room,
    narrow,Zoom.move_point,widen_point]
  exact Symmetry.Cube.permutes h o hO hi _ _ (joined g l z i w b hz x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
