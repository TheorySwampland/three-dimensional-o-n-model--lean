module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Display
import Mathlib.Tactic.Ring

/-! Each coefficient of an observed loop reads one diagram per term of the finite insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

variable (a : Atom ι F u) (h : Room F u η γ) (p : Placement F u)
    (o : F.Tables)

/-- The functional on graph measures represented by an exterior family. -/
def observe (h : Room F u η γ) (o : F.Tables) (x : (ι → ℝ) → Table.Map F.Tone)
    (O : Family) (z : ι → ℝ) :=
  pairing h.fit.one h.upper η O o (x z)

namespace Atom

variable (x : (ι → ℝ) → Table.Map F.Tone) (O : Family)

theorem observe_zero (z : ι → ℝ) :
    observe h o x O z (a.input η z) = a.scalar o η x O 0 z := by
  rw [input,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,observe,pairing_point]
  rfl

theorem observe_advance (n : ℕ) (z : ι → ℝ) :
    observe h o x O z (h.advance n (a.input η z)) =
      γ^(n+1) * a.scalar o η x O (n+1) z := by
  rw [input,map_sum,map_sum,scalar,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,h.advance_point,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    observe,pairing_point,mul_left_comm]
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

def loop : Loop ι κ :=
  h.display p o x (a.input η) (observe h o x O)

theorem loop_base (z : ι → ℝ) :
    (a.loop h p o x O).direct z 0 = a.scalar o η x O 0 z := by
  rw [loop,h.display_zero,observe_zero]

theorem loop_direct (n : ℕ) (z : ι → ℝ) :
    (a.loop h p o x O).direct z (n+1 : ℕ) = γ^(n+1) * a.scalar o η x O (n+1) z := by
  rw [loop,Nat.cast_succ,h.display_positive,observe_advance]

theorem loop_source (n : ℕ) (z : ι → ℝ) (i : κ) :
    (a.loop h p o x O).source z (n+1 : ℕ) i =
      γ^(n+1) * ∑ j, F.ends.left i j * a.scalar o η x (F.topWord j Frame.unit.2) (n+1) z := by
  rw [loop,Nat.cast_succ,h.display_source,outer_apply,Slot.row,_root_.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply,smul_eq_mul,mul_left_comm (γ^(n+1))]
  exact congrArg (_ * ·) (a.observe_advance h o x _ n z)

theorem loop_edge (n : ℕ) (z : ι → ℝ) (j : κ) :
    (a.loop h p o x O).edge n z (Pi.single j 1) =
      γ^(n+1) * (template ι p j).scalar o η x O (n+1) z := by
  change observe h o x O z (h.advance n (p.column η (Pi.single j 1))) = _
  rw [← template_input p j η z,observe_advance]

end Atom

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
