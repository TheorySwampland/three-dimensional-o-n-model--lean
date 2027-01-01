module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Register

/-! A pair of compatible row tests factors through one score on
sites and unordered nodes. The score absorbs the output price. -/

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

def score (η : Wide) (y : Token F u r Y) (v : Table.Map (Site × Fiber F u r Y))
    (i : Site) (A : Finset Item) :=
  if h : ∃ q : Site × Fiber F u r Y, q.2 ∈ valid (track (tag y) q).1 ∧
      i = q.1 ∧ A = nodes q.2.val then
    Slot.price F η.val h.choose.2.val * v h.choose
  else 0

include e h hv

theorem left {p : Site × Fiber F u r X} (hp : p.2 ∈ valid (track (tag x) p).1) :
    Slot.price F η.val p.2.val * f p = polarity g.2 p.2.val *
      score η y v (site g.1 p.1) ((nodes p.2.val).image (Cube.item g)) := by
  have he := rotate e h hp
  rw [score,dite_eq_left he]
  exact hv p _ hp he.choose_spec.1 he.choose_spec.2.1 he.choose_spec.2.2

theorem right {q : Site × Fiber F u r Y} (hq : q.2 ∈ valid (track (tag y) q).1) :
    Slot.price F η.val q.2.val * v q = score η y v q.1 (nodes q.2.val) := by
  obtain ⟨p,hp,h₁,h₂⟩ := rotate (inverse_set e) (inverse_match h) hq
  have hi : site g.1 p.1 = q.1 := by rw [← h₁]; simp
  have hn : (nodes p.2.val).image (Cube.item g) = nodes q.2.val := by
    rw [← h₂,image_image]
    simp [Function.comp_def,Cube.item_mul,Cube.item_one]
  apply mul_left_cancel₀ (abs_pos.mp (by rw [Mark.Orbit.abs_polarity]; exact one_pos) :
    polarity g.2 p.2.val ≠ 0)
  rw [← hv p q hp hq hi hn,left e h hv hp,hi,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
