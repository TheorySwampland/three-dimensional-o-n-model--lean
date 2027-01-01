module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Subtraction

/-! The scalar subtraction has zero new depth. Its title is moved
with the volume point, even when the diagram itself is unchanged. -/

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

open Acceleration.Start.Local (Placement tone vacant subtraction Row)
open Acceleration.Start.Local renaming site → tile
variable (p : Placement F u r U T b)
    {z : Space} {c : ℝ} {i : Fin F.ends.count} {n : ℕ}

theorem vacuum_valid (x : Token F u r X) (z : Site) :
    chart x ∈ valid (track (tag x) (z,chart x)).1 := by
  simp only [track]
  split
  next hz =>
    exact ⟨insert_subset hz x.property.1,
      (show Carrier F u r (tag x) (chart x).val from x.property.2).enlarge le_rfl
        (subset_insert _ _)⟩
  exact x.property

def scalar (T b : ℝ) (hc : 1 ≤ c) (x : Token F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :=
  ∫ z in region r X, subtraction F T b ((chart x).val,z) *
    Row.testAt hc (Row.depth (chart x)) f (tile r z,chart x)

include e h hv p in
theorem vacuum (hc : 1 ≤ c) :
    Slot.price F η.val (chart x).val * scalar T b hc x f =
      polarity g.2 (chart x).val * (Slot.price F η.val (chart y).val * scalar T b hc y v) := by
  rw [scalar,scalar,← mul_assoc (polarity ..),← integral_const_mul,← integral_const_mul]
  refine integral e p.spacing _ _ ?_
  intro z _ hs
  have he : subtraction F T b ((chart y).val,Cube.spin g.1 z) =
      subtraction F T b ((chart x).val,z) := by
    by_cases hh : ((chart x).val,z) ∈ vacant F T b
    · rw [subtraction,subtraction,Set.indicator_of_mem hh,
        Set.indicator_of_mem ((vacant_iff h.2 ..).mp hh)]
      simp only [tone_eq h.2]
    rw [subtraction,subtraction,Set.indicator_of_notMem hh,
      Set.indicator_of_notMem (mt (vacant_iff h.2 ..).mpr hh)]
  have hh := hv _ _ (vacuum_valid x (tile r z)) (vacuum_valid y (tile r (Cube.spin g.1 z)))
    hs.symm h.2
  simp only [Row.testAt_apply,Nat.sub_self,pow_zero,one_mul,he]
  rw [mul_left_comm,mul_left_comm (polarity .. * _),mul_assoc (polarity ..)]
  exact congrArg _ hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
