module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Socket

/-! With the unused positions set to vacuum, open the isolated child
against the smaller exterior and move it to its measured socket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (vacuum)
open Slot (Local Mass point Room)
open Support (Fiber Space)
open Cluster (Scheme)
open Lag (Collar)
open Initial (Tested)
open Initial.Place (Invariant)
open Symmetry.Cube (probe)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ γ : ℝ} {n m k : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) (o : F.Tables)
    (z : Site) (S : Finset (Grid m)) (i : Grid m) (c : Collar F u r (r*δ/10) n)
    (hc : (width m:ℝ) = F.ratio.val^(n+k))
    {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include hc hO hi

theorem vacant (M : Space F (r*(1/2+δ)) r {address z i}) :
    view h o g.room z O r (assembly g l η z S i (fun _ => vacuum F u η) M) =
    probe h o (port (c.cut i) O) (Initial.Window.shrink h k
      (Bundle.home (address z i) (Bundle.extend F r g.room _ M))) := by
  rw [← Narrow.read_cut h o _ hO hi (Narrow.open_cut g h c i)]
  have hp := tested_cut h (c.cut i) (show Tested (probe h o O) from ⟨_,fun _ => rfl⟩)
  obtain ⟨T,hT⟩ := hp
  obtain ⟨T',hT'⟩ := Initial.Window.shrink_tested h k T
  let L := ((probe h o O).comp ((c.cut i).push h)).comp (Initial.Window.shrink h k)
  have ht : Tested L := ⟨T',fun y => (hT _).trans (hT' y)⟩
  have ht₁ := Turn.tested_reindex (Bundle.recenter (F := F) (u := u) (r := r) (address z i))
    (Bundle.measurable_recenter _) ht
  have ht₂ : Tested ((L.comp (Bundle.home (address z i))).comp (Bundle.extend F r g.room _)) :=
    Turn.tested_reindex _ _ ht₁
  let W := fun _ : ↥S => Initial.Place.blank F u
  refine congrFun (on_points η (tested_active g l η z S i (view_tested h o g.room z O)
    (point η ∘ W ∘ digit z S i)) ht₂ ?_) M
  intro w
  simp only [L,ContinuousLinearMap.comp_apply,assembly_point,view_point,
    Bundle.extend,Start.includeCell_point,Bundle.home_point,Initial.Window.shrink_point,Lag.Cut.point]
  exact Narrow.permutes h o hi hO g.room _ _ (vacant_nodes g l z i c hc S w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow
end
