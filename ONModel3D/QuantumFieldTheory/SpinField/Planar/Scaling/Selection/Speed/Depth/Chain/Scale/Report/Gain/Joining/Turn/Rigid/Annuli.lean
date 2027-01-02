module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Index

/-! Combine the exact shell sequence over all point addresses, first at a fixed enumeration and then on the finite set of actual magnetic points. -/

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
open Address (report atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
open Room (tag Margins)
open Transfer.Shell (word integrand location density)
variable {ℓ : ℕ} {a : Wide} {i₀ i₁ : Item} {x₀ : Point 2}

variable (h : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hv : Carrier F u r Y v)
    (hm : IsPoint w m) (hl : IsPoint v ℓ)
    (L g' : Table.Map ℕ)
    (d : Transfer.Vector F) (D : Transfer.Dual F)
    (a : Wide)
variable {J J' : Site → Values} {x : Fiber F u r X} {y₀ : Fiber F u r Y}
    {g₀ : Group3}

def halos (T : Tuning κ) (W : Values) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (L g' : Table.Map ℕ) (a : Wide) (δ : ℝ) (x : Fiber F u r X) (J : Site → Values) :=
  ∑ m ∈ range x.val.1, if IsPoint x.val m then
    Transfer.Shell.raw F T W (J (atPoint δ m x)) d D L g' (a,m,x.val) else 0

include h hs in
theorem halos_shift {z : Point 2} (he : y₀.val = (displacement z).family x.val)
    (hW : InOrder z F u r X W W)
    (hJ : ∀ i ∈ nodes x.val, InOrder z F u r X (J (Address.report F u δ r X i))
      (J' (Address.report F u δ r Y ((displacement z).item i)))) :
    halos T W d D L g' a δ x J = halos T W d D L g' a δ y₀ J' := by
  rw [halos,halos,he]
  refine sum_congr rfl fun m _ => ?_
  rw [(displacement z).isPoint]
  split
  · rename_i hm
    rw [atPoint,atPoint,he,(displacement z).leg_item hm]
    exact halo_shift h hs x.property hm L g' d D a hW (hJ _ (leg_mem hm))
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
