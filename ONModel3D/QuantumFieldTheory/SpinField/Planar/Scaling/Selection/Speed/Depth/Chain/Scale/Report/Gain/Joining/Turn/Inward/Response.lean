module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Increment

/-! Pass through the volume integral and the compensated arm sum.
A mark of depth n contributes exactly the same discount on both sides. -/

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

def arm (η : Wide) (T b : ℝ) (hc : 1 ≤ c) (x : Token F u r X)
    (f : Table.Map (Site × Fiber F u r X)) (i : Fin F.ends.count) (n : ℕ) :=
  ∫ z in region r X, restrictDensity F i T b η n ((chart x).val,z) *
    Row.testAt hc (Row.depth (chart x)) f (output i T b n (chart x) z)

def response (η : Wide) (T b c : ℝ) (y : Token F u r Y)
    (v : Table.Map (Site × Fiber F u r Y)) (S : Finset Item) (n : ℕ) :=
  (c⁻¹)^n * ∫ z in region r Y, sample η T b n y v S z

include e h hv p

theorem right_arm (hc : 1 ≤ c) (i : Fin F.ends.count) (n : ℕ) :
    Slot.price F η.val (chart y).val * arm η T b hc y v i n =
      response η T b c y v (nodes (F.lowWord i)) n := by
  rw [arm,Placement.reduced_integral hc p,response,mul_left_comm,← integral_const_mul]
  refine congrArg _ (setIntegral_congr_fun (region_measurable r Y) ?_)
  intro z hz
  exact right_point e h hv p hz i n

theorem left_arm (hc : 1 ≤ c) (i : Fin F.ends.count) (n : ℕ) :
    Slot.price F η.val (chart x).val * arm η T b hc x f i n =
      (polarity g.2 (chart x).val * polarity g.2 (F.lowWord i)) *
        response η T b c y v ((nodes (F.lowWord i)).image (Cube.item g)) n := by
  rw [arm,Placement.reduced_integral hc p,response,mul_left_comm,
    mul_left_comm (polarity .. * _)]
  congr 1
  rw [← integral_const_mul,← integral_const_mul]
  refine integral e p.spacing _ _ ?_
  intro z hz he
  exact left_point e h hv p hz he i n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
