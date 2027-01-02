module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Ordered

/-! The physical contact term is supported at the addressed old point. Translation preserves the complete term, including the actual scalar coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}
open Transfer.Bulk (domain display mass ball site_input Size)
open Acceleration.Start.Local (region)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open MeasureTheory
variable {y y' : Space} {b K : ℝ}
set_option maxHeartbeats 700000
open Room (bottom socket)
open Contact (leg entry)
open Address (atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
variable (z : Point 2)
local notation "L₀" => displacement z
variable {G : Frame κ} {o : F.Tables}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ℓ : ℕ} (M : Motor F T ℓ o)
    (hp : G.period = F.period) (hl : G.long = F.long) (he : G.ends = F.ends)
    (hs : Contact.Setup G T u)
    {x : Fiber G u r X} {y₀ : Fiber G u r Y}
    (hm : y₀.val = (displacement z).family x.val)
    {J J' : Site → Values}
    (hJ : ∀ i ∈ nodes x.val, InOrder z G u r X (J (Address.report G u δ r X i))
      (J' (Address.report G u δ r Y ((displacement z).item i))))

open Contact (exterior)
include hp hl he hs hm hJ in
theorem shift_contact (W : Values) (ν : Fin ℓ → ℝ) (i : Contact.End G) (j : Fin ℓ) :
    exterior M W J ν (Contact.move he i) j (fun m => atPoint δ m x) x.val =
      exterior M W J' ν (Contact.move he i) j (fun m => atPoint δ m y₀) y₀.val := by
  rw [exterior,exterior,hm]
  refine tsum_congr fun n => sum_congr rfl fun m _ => ?_
  rw [(L₀).isPoint]
  split
  · rename_i hh
    have hx := leg_mem hh
    have he' := edit_supported hs i n x.property (mem_filter.mpr ⟨hx,hh.2⟩)
    obtain ⟨_,ha⟩ := hs.ample
    have hv := hJ _ hx _ he'
    rw [shifted_edit z ha.margins] at hv
    have ha' : atPoint δ m y₀ = Address.report G u δ r Y ((L₀).item (leg x.val m)) := by
      rw [atPoint,hm,(L₀).leg_item hh]
    rw [← Contact.output_move hp hl he,← Contact.output_move hp hl he,ha']
    simp only [Contact.entry,Flow.root,(L₀).leg_item hh,shifted_color]
    exact congrArg (_ * ·) hv
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
