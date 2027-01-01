module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Price

/-! At a point of integration the right row is the common score.
On the left the only two new factors are the signs of the input
and of the low word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Acceleration.Start (Token tag chart)
open Precision.Seed (valid)
open Precision.Seed.Bare (track)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Turn.Seed (Match RowTest tracked)
open Acceleration.Support (Carrier)

variable {x : Token F u r X} {y : Token F u r Y}
    (e : X.image (site g.1) = Y) (h : Match g x y)

variable {f : Table.Map (Site × Fiber F u r X)} {v : Table.Map (Site × Fiber F u r Y)}
    (hv : RowTest η g x y f v)

open Acceleration.Start.Local (Placement tone added output branch vacant restrictDensity density Row)
open Acceleration.Start.Local renaming site → tile
variable (p : Placement F u r U T b)
    {z : Space} {c : ℝ} {i : Fin F.ends.count} {n : ℕ}

include e h hv p

theorem right_point (hz : z ∈ region r Y) (i : Fin F.ends.count) (n : ℕ) :
    Slot.price F η.val (chart y).val *
      (restrictDensity F i T b η n ((chart y).val,z) * v (output i T b n (chart y) z)) =
    sample η T b n y v (nodes (F.lowWord i)) z := by
  by_cases hc : ((chart y).val,z) ∈ vacant F T b
  · have hh := valid_output p y hz hc i n
    rw [cancel p y hz hc,right e h hv hh.2,hh.1,added_nodes,sample,ite_eq_left hc]
    rfl
  rw [sample,ite_eq_right hc,restrictDensity,Set.indicator_of_notMem hc,zero_mul,mul_zero]

theorem left_point (hz : z ∈ region r X)
    (hs : tile r (Cube.spin g.1 z) = site g.1 (tile r z)) (i : Fin F.ends.count) (n : ℕ) :
    Slot.price F η.val (chart x).val *
      (restrictDensity F i T b η n ((chart x).val,z) * f (output i T b n (chart x) z)) =
    (polarity g.2 (chart x).val * polarity g.2 (F.lowWord i)) *
      sample η T b n y v ((nodes (F.lowWord i)).image (Cube.item g)) (Cube.spin g.1 z) := by
  have hm := vacant_iff h.2 F T b z
  by_cases hc : ((chart x).val,z) ∈ vacant F T b
  · have hh := valid_output p x hz hc i n
    have he : site g.1 (output i T b n (chart x) z).1 = tile r (Cube.spin g.1 z) := hs.symm
    rw [cancel p x hz hc,left e h hv hh.2,he,hh.1,added_sign,added_turn h.2,
      sample,ite_eq_left (hm.mp hc),mul_left_comm]
    simp only [rate,tone_eq h.2]
  rw [sample,ite_eq_right (mt hm.mpr hc),restrictDensity,
    Set.indicator_of_notMem hc,zero_mul,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
