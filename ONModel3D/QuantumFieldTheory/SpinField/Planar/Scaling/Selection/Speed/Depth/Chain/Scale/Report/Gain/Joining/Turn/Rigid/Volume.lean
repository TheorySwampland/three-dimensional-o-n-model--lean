module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Region

/-! Rotate the full volume response. The nearest-cell boundary may be discarded only in the almost-everywhere change of variables. -/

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
open Acceleration.Start.Local (site_add integral_region_add)
open Acceleration
variable {J J' : Site → Values} {g₀ : Group3}
    (h : Room.Ample F T K) (hs : Contact.Setup F T u) (hb : Size F u r b)
    (hw : Carrier F u r X w) (hv : Carrier F u r Y v)
    (L : Table.Map ℕ)
    (d : Transfer.Vector F) (D : Transfer.Dual F)
local notation "location" => Acceleration.Start.Local.site

include h hs hb hw hv in
theorem volume_turn (e : X.image (site g₀.1) = Y)
    (he : (nodes w).image (Cube.item g₀) = nodes v)
    (hW : Covariant (turning g₀) F u r X Y W W)
    (hJ : ∀ i ∈ X, Covariant (turning g₀) F u r X Y (J i) (J' (site g₀.1 i)))
    (hd : Turn.Column.uniform F d) (hD : Fixed F D g₀) :
    (∫ y in region r X, display F T b r Set.univ W J d D L w y) =
      polarity g₀.2 w * ∫ y in region r Y, display F T b r Set.univ W J' d D L v y := by
  rw [← integral_const_mul]
  refine Inward.integral e hb.spacing _ _ (fun y hy hsite => ?_)
  have he' : (nodes w).image (turning g₀).item = nodes v := by rw [turned_item,he]
  have hdom := (turning g₀).volume_domain F T he'
    (show WithLp.ofLp (Cube.spin g₀.1 y) = (turning g₀).point (WithLp.ofLp y) by
      rw [turned_point]; rfl)
  rw [display,display,Set.inter_univ]
  by_cases hy' : (w,y) ∈ domain F T
  · rw [Set.indicator_of_mem hy',Set.indicator_of_mem (hdom.mp hy')]
    dsimp only
    have hx : location r y ∈ X := hy
    have hz : location r (Cube.spin g₀.1 y) ∈ Y := by
      rw [hsite,← e]
      exact mem_image_of_mem _ hx
    have hy₁ := site_input h hs hb hw hy'
    have hy₂ := site_input h hs hb hv (hdom.mp hy')
    have hq := ball_turn F T b y he
    rw [insert_eq_of_mem hx] at hy₁
    rw [insert_eq_of_mem hz,hq] at hy₂
    rw [hsite,(turning g₀).mass_same hq,hq,mul_left_comm (polarity ..)]
    exact congrArg (_ * ·) (local_link hs hW (hJ _ hx) he' hd hD L hy₁ hy₂)
  rw [Set.indicator_of_notMem hy',Set.indicator_of_notMem (mt hdom.mpr hy'),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
