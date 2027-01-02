module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Item

/-! A change in the order of a registered diagram preserves membership in the smaller support. Hence zero extension preserves paired tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

open Acceleration.Start (chart tag entry measurable_chart measurable_tag)
open Acceleration.Support (Carrier measurable_carrier unit)
open Precision.Seed (valid reduce restrict)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {a : Wide}

open Turn.Seed (Match Dual Rotates)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item item_one)
open Network.Flow.Mark.Orbit (polarity)

theorem retained {x y : Token G u r X} (he : tag x = tag y)
    (hn : nodes (chart x).val = nodes (chart y).val) (hx : x ∈ interior u₁) :
    y ∈ interior u₁ := by
  change Carrier G u₁ r (tag x) (chart x).val at hx
  change Carrier G u₁ r (tag y) (chart y).val
  rw [← he]
  refine ⟨(chart y).property.1,(chart y).property.2.1,fun i => ?_⟩
  have hi : (chart y).val.2 i ∈ nodes (chart x).val :=
    hn.symm ▸ (mem_nodes.mpr ⟨i,rfl⟩ : (chart y).val.2 i ∈ nodes (chart y).val)
  obtain ⟨j,hj⟩ := mem_nodes.mp hi
  rw [← hj]
  exact hx.2.2 j

theorem dual {f g : Table.Map (Token G u₁ r X)} (h : Dual a 1 f g) :
    Dual a 1 (extended hu f) (extended hu g) := by
  intro x y hxy
  have he : tag x = tag y := by
    have ht (i : Site) : site (1 : Group3).1 i = i := by
      change site 1 i = i
      rw [map_one]
      rfl
    exact ((image_congr (s := tag x) (g := id) (fun i _ => ht i)).trans image_id).symm.trans hxy.1
  have hn : nodes (chart x).val = nodes (chart y).val := by
    simpa only [show item 1 = id from funext item_one,image_id] using hxy.2
  by_cases hx : x ∈ interior u₁
  · have hy := retained he hn hx
    rw [extended,extended,N.pull_apply,N.pull_apply,ite_eq_left hx,ite_eq_left hy,
      one_mul,one_mul,shrinkTo,shrinkTo,dite_eq_left hx,dite_eq_left hy]
    exact h ⟨x.val,x.property.1,hx⟩ ⟨y.val,y.property.1,hy⟩ hxy
  have hy : y ∉ interior u₁ := fun hy => hx (retained he.symm hn.symm hy)
  rw [extended,extended,N.pull_apply,N.pull_apply,ite_eq_right hx,ite_eq_right hy,
    zero_mul,zero_mul,mul_zero,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
