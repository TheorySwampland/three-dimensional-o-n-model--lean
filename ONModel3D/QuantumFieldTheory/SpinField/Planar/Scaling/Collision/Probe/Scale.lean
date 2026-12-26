module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Definition

/-! Restore the magnetic units for the physical insertions. Each
marked site adds two spin factors. In the pair subtraction a bare
two-point link supplies the same two factors as a dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Ring (Stack spinUnit link scaled)
open Replica
open Replica.Free (Legs)

variable (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (P N : Legs)

theorem extra_base :
    extra ν z S n P N [] [] =
      spinUnit z n ^ (P.length + N.length) * Layer.measure ν (S.field z n) Finset.univ P N 1 := by
  rw [Layer.measure, Free.insert_one]
  rfl

theorem extra_mark (i : Site) :
    mark (extra ν z S n P N) i [] [] =
      2 * (spinUnit z n ^ (P.length + N.length + 2) *
        Layer.measure ν (S.field z n) Finset.univ P N (Replica.Probe.single i)) := by
  simp only [mark, extra, Stack.read, scaled, Layer.read, Layer.measure, Free.insert_single,
    Fintype.sum_bool, Bool.not_true, Bool.not_false, List.cons_append, List.nil_append,
    List.length_cons, pow_add]
  ring

theorem extra_pair (i j : Site) :
    pair (link ν z n i j) (extra ν z S n P N) i j =
      spinUnit z n ^ (P.length + N.length + 4) *
        Layer.measure ν (S.field z n) Finset.univ P N
          (Response.physicalPair (Free.edge ν i j) i j) := by
  rw [Layer.measure, Free.insert_physicalPair]
  simp only [pair, dipole, extra, Stack.read, scaled, Layer.read, link, Free.edge,
    List.cons_append, List.nil_append, List.length_cons, pow_add,
    ← Finset.mul_sum, ← Finset.sum_div]
  ring

theorem extra_triple (i j k : Site) :
    triple (extra ν z S n P N) i j k =
      spinUnit z n ^ (P.length + N.length + 6) *
        Layer.measure ν (S.field z n) Finset.univ P N (Free.triple i j k) := by
  simp only [triple, extra, Stack.read, scaled, Layer.read, Layer.measure, Free.insert_triple,
    List.cons_append, List.nil_append, List.length_cons, pow_add,
    ← Finset.mul_sum, ← Finset.sum_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
