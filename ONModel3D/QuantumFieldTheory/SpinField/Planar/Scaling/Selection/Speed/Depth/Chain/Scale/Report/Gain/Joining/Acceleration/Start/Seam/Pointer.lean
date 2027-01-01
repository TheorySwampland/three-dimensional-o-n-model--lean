module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Left

/-! The actual row number of each template leg is the original exterior length plus its index in the template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Tip

abbrev Leg (F : Frame κ) (b : Pair F) := Fin (Motor.word F false b.2).size

def pointer (b : Pair F) (l : Leg F b) (p : Root) := (half F false p).1.1 + l.val

def location (b : Pair F) (l : Leg F b) (p : Root) : Root :=
  (p.1,pointer b l p,outer F b p)

theorem measurable_location (b : Pair F) (l : Leg F b) : Measurable (location b l) :=
  measurable_fst.prodMk (((measurable_length.comp (measurable_half F false).fst).add_const
    l.val).prodMk (measurable_outer ..))

theorem index_lt (b : Pair F) (l : Leg F b) (p : Root) :
    pointer b l p < (outer F b p).1 :=
  Nat.add_lt_add_left l.isLt _

theorem tip (b : Pair F) (l : Leg F b) (p : Root) :
    Start.Contact.leg (outer F b p) (pointer b l p) =
      Motor.tip F false b.2 l (half F false p) := by
  let j : Fin ((Motor.word F false b.2).at F.ends.unit (half F false p).2).1 := l
  let a : Fin (outer F b p).1 := Fin.natAdd (half F false p).1.1 j
  have he : Start.Contact.leg (outer F b p) (pointer b l p) = (outer F b p).2 a :=
    slot_eq _ a 0
  rw [he]
  simp only [a,outer,Motor.capped,Flow.join,Fin.append_right]
  rfl

theorem point (b : Pair F) (l : Leg F b) (p : Root) :
    IsPoint (outer F b p) (pointer b l p) := by
  refine ⟨index_lt b l p,?_⟩
  change (Start.Contact.leg (outer F b p) (pointer b l p)).marks = 0
  rw [tip]
  rfl

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
