module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Addition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancel the input price against its denominator in each new-arm
term. The hard support predicate is used before evaluating a test. -/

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

include p in
theorem valid_output (x : Token F u r X) (hz : z ∈ region r X)
    (hc : ((chart x).val,z) ∈ vacant F T b) (i : Fin F.ends.count) (n : ℕ) :
    (output i T b n (chart x) z).2.val = added F i T b n (chart x).val z ∧
      (output i T b n (chart x) z).2 ∈
        valid (track (tag x) (output i T b n (chart x) z)).1 := by
  have hr := p.support (w := chart x) (Y := tag x) x.property.1 x.property.2 hz hc i n
  have ht : (track (tag x) (output i T b n (chart x) z)).1 = insert (tile r z) (tag x) :=
    ite_eq_left (show tile r z ∈ X from hz)
  rw [ht]
  exact ⟨hr.1,insert_subset (show tile r z ∈ X from hz) x.property.1,hr.2⟩

def rate (F : Frame κ) (T b : ℝ) (n : ℕ) (w : Flow.Family) (z : Space) :=
  ((tone F T b w z).val^3)⁻¹ * (F.ratio.val^3)^(n+1)

include p in
theorem cancel (x : Token F u r X) (hz : z ∈ region r X)
    (hc : ((chart x).val,z) ∈ vacant F T b) (i : Fin F.ends.count) (n : ℕ) (a : ℝ) :
    Slot.price F η.val (chart x).val * (restrictDensity F i T b η n ((chart x).val,z) * a) =
      rate F T b n (chart x).val z * (Slot.price F η.val (output i T b n (chart x) z).2.val * a) := by
  rw [restrictDensity,Set.indicator_of_mem hc,(valid_output p x hz hc i n).1]
  simp only [density,rate]
  have hp := (Slot.price_pos F η.val (chart x).val).ne'
  field_simp

def sample (η : Wide) (T b : ℝ) (n : ℕ) (y : Token F u r Y)
    (v : Table.Map (Site × Fiber F u r Y)) (S : Finset Item) (z : Space) :=
  if ((chart y).val,z) ∈ vacant F T b then
    rate F T b n (chart y).val z * score η y v (tile r z)
      (nodes (chart y).val ∪ picture F n z (tone F T b (chart y).val z) S) else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
