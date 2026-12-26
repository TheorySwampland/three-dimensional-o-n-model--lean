module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero.Integral

/-! Permuting the legs of each sign, reversing all signs, or exchanging
the two copies preserves the total number of legs. The normalized
readings inherit all three symmetries of the physical integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica
open Free (Dose Legs swap)

variable {K : Type} (ν : State) (z : UnitFn) (n : ℕ) (f : K → Dose) (s : Finset K)

theorem scaled_swap (P N : Legs) :
    scaled ν z n f s (swap P) (swap N) = scaled ν z n f s P N := by
  rw [scaled, scaled, Layer.read, Layer.read, Free.physical_swap]
  simp only [swap, List.length_map]

theorem scaled_perm {P P' N N' : Legs} (hp : P.Perm P') (hn : N.Perm N') :
    scaled ν z n f s P N = scaled ν z n f s P' N' := by
  rw [scaled, scaled, hp.length_eq, hn.length_eq, Layer.read, Layer.read,
    Free.physical_perm ν _ hp hn]

theorem scaled_comm (P N : Legs) :
    scaled ν z n f s P N = scaled ν z n f s N P := by
  rw [scaled, scaled, add_comm P.length, Layer.read, Layer.read, Free.physical_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
