module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Local

/-! The derivative density on an actual annulus transforms with the single sign of the old magnetic state. Both sides may enumerate their vertices differently. -/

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

variable {R}
include h hs hw hv hm hl in
theorem interval_turn
    (he : (nodes w).image R.item = nodes v)
    (hi : leg v ℓ = R.item (leg w m))
    (hW : Covariant R F u r X Y W W)
    (hV : Covariant R F u r X Y V P)
    (hd : Turn.Column.uniform F d) (hD : Fixed F D R.turn)
    (y : Point 2) (n : ℕ) :
    integrand F T W V d D L (((a,m,w),n),y) =
      polarity R.turn.2 w * integrand F T W P d D L (((a,ℓ,v),n),R.point y) := by
  have hiff : (((a,m,w),n),y) ∈ Transfer.Shell.domain F T ↔
      (((a,ℓ,v),n),R.point y) ∈ Transfer.Shell.domain F T :=
    R.shell_domain F T n y hi
  by_cases hy : (((a,m,w),n),y) ∈ Transfer.Shell.domain F T
  · have h₁ := Passage.halo_input h hs.fit hs.templates hs.small hw hm
      (show ((entry m w,n),y) ∈ F.shells T from hy)
    have h₂ := Passage.halo_input h hs.fit hs.templates hs.small hv hl
      (show ((entry ℓ v,n),R.point y) ∈ F.shells T from hiff.mp hy)
    have hu := R.shell_image F T n hm hi he
    have hq := R.around F T.fine hu y
    dsimp only at h₁ h₂
    rw [hq] at h₂
    have hr := local_link hs hW hV hu hd hD L h₁ h₂
    rw [shell_sign R.turn hs.fit hw.1 hm] at hr
    rw [integrand,integrand,density,density,Set.indicator_of_mem hy,
      Set.indicator_of_mem (hiff.mp hy)]
    simp only [location,word,Transfer.Shell.root,hq,hr]
    rw [mul_left_comm]
    rfl
  simp only [integrand,density,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem (mt hiff.mpr hy),zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
