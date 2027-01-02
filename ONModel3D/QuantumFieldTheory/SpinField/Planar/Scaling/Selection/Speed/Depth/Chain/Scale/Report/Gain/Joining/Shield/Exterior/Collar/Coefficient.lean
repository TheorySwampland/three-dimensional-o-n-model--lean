module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Successor

/-! Keep the explicit order of the input separate from the order of the physical table. Both contribute to differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Precision.Shuffle (splitAt)

abbrev Reading (F : Frame κ) (u r : ℝ) (V : Finset Site) :=
  Wide → ℕ → Table.Map (Fiber F u r V)

abbrev Input (F : Frame κ) (u r : ℝ) (X : Finset Site) := ℕ → Space F u r X

def value (h : RoomFor r u u u X Y V) (a : Wide) (μ : Input F u r X)
    (ν : Space F u r Y) (T : Reading F u r V) (m : ℕ) :=
  splitAt m fun i j => pair h a (μ i) ν (T a j)

namespace Step

variable (s : Step η θ) (D : Program F u r η θ B)
    (hx : X ⊆ L) (μ : Input F u r X) (ν : Space F u r Y)
    (T : Reading F u r V)

def carry : Input F u r L := fun i => (s.hold hx).push (μ i)

def advance : Input F u r L := fun j =>
  ((j+1:ℕ):ℝ) • s.carry hx μ (j+1) +
    splitAt j fun i k => (s.move D hx k).push (μ i)

def generator (m : ℕ) : Table.Map (Fiber F u r V) :=
  splitAt m fun i j => (s.move D (Subset.refl V) i).testTable (T s.b j)

theorem generator_apply (m : ℕ) (w : Fiber F u r V) :
    s.generator D T m w = damp F (s.a.val-s.b.val) w.val *
      ∑ i ∈ range (m+1), N.eval _ ((plain (D V)).run s.b i w) (T s.b (m-i)) := by
  change Table.eval w (s.generator D T m) = _
  rw [generator,splitAt,map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Table.eval_apply,s.move_apply]
  rfl

def slope (h : RoomFor r u u u X Y V) (m : ℕ) :=
  splitAt m fun i j =>
    ((i+1:ℕ):ℝ) * pair h s.a (μ (i+1)) ν (T s.a j) +
      pair h s.a (μ i) ν (s.generator D T j)

theorem slope_eq (h : RoomFor r u u u X Y V)
    (he : ∀ j, s.generator D T j = ((j+1:ℕ):ℝ) • T s.a (j+1)) (m : ℕ) :
    s.slope D μ ν T h m = ((m+1:ℕ):ℝ) * value h s.a μ ν T (m+1) := by
  rw [slope,value,← smul_eq_mul,Precision.Shuffle.derivative]
  refine Precision.Shuffle.congr fun i j _ => ?_
  simp only [he,map_smul,smul_eq_mul]

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
