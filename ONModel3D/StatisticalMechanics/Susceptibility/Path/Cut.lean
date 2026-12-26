module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Reading

/-! Cut a marked copy out of a path with two field endpoints. The product
rule for the second mark separates the same copy from the two possible
orders of distinct copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

def incoming (x : V) : Weight (Record V E) :=
  ∑ y, scalar (ENNReal.ofReal (f y)) * tracked A y x

def outgoing (x : V) : Weight (Record V E) :=
  ∑ y, scalar (ENNReal.ofReal (f y)) * tracked A x y

/-- Both orientations are counted, so the final path sum will be divided by two. -/
def directed : Weight (Record V E) := ∑ x, scalar (ENNReal.ofReal (f x)) * outgoing A f x

@[simp] theorem forget_incoming (x : V) : along forget (incoming A f x) = arm A f x := by
  simp only [incoming, arm, map_sum, map_mul, along_scalar, forget_tracked]
  exact Finset.sum_congr rfl fun y _ => by rw [segment_symm A y, mul_comm]

@[simp] theorem forget_outgoing (x : V) : along forget (outgoing A f x) = arm A f x := by
  simp only [outgoing, arm, map_sum, map_mul, along_scalar, forget_tracked]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mark_incoming (d : Arc E) (x : V) :
    mark (multiplicity d) (incoming A f x) = incoming A f (origin A d) *
      (recorded A).edge d * tracked A (dest A d) x := by
  simp only [incoming, map_sum, mark_mul, mark_scalar, zero_mul, zero_add, tracked_mark,
    Finset.sum_mul, mul_assoc]

theorem mark_outgoing (d : Arc E) (x : V) :
    mark (multiplicity d) (outgoing A f x) = tracked A x (origin A d) *
      (recorded A).edge d * outgoing A f (dest A d) := by
  simp only [outgoing, map_sum, mark_mul, mark_scalar, zero_mul, zero_add, tracked_mark,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mark_directed (d : Arc E) :
    mark (multiplicity d) (directed A f) = incoming A f (origin A d) *
      (recorded A).edge d * outgoing A f (dest A d) := by
  simp only [directed, map_sum, mark_mul, mark_scalar, zero_mul, zero_add, mark_outgoing,
    incoming, Finset.sum_mul, mul_assoc]

def sameCut (d : Arc E) : Weight (V → ℕ) :=
  scalar (rate A d) * (arm A f (origin A d) * arm A f (dest A d))

def orderedCut (d e : Arc E) : Weight (V → ℕ) :=
  scalar (rate A d * rate A e) *
    (arm A f (origin A d) * arm A f (dest A e) * segment A (dest A d) (origin A e))

theorem cut_twice (d e : Arc E) :
    along forget (mark (multiplicity e) (mark (multiplicity d) (directed A f))) =
      (if d = e then sameCut A f d else 0) + orderedCut A f d e + orderedCut A f e d := by
  rw [mark_directed, mark_mul, mark_mul, mark_edge, mark_incoming, mark_outgoing]
  simp only [map_add, map_mul, forget_edge, forget_incoming, forget_outgoing, forget_tracked,
    apply_ite (along forget), map_zero, sameCut, orderedCut]
  split_ifs <;> ring

variable {f}

omit [DecidableEq E] in
theorem read_sameCut (hf : 0 ≤ f) (d : Arc E) :
    Valued ((sameCut A f d).read (vacuum A f))
      (A.J d.1 * pair A f (origin A d) (dest A d)) := by
  rw [sameCut, scalar_mul_read]
  exact (Valued.ofReal (A.ferro _)).mul (read_pair A hf _ _)

omit [DecidableEq E] in
theorem read_orderedCut (hf : 0 ≤ f) (d e : Arc E) :
    Valued ((orderedCut A f d e).read (vacuum A f)) (separated A f d e) := by
  rw [orderedCut, scalar_mul_read]
  exact ((Valued.ofReal (A.ferro _)).mul (Valued.ofReal (A.ferro _))).mul (read_tag A hf _ _ _ _)

def directCost (f : V → ℝ) (d e : Arc E) : ℝ :=
  (if d = e then A.J d.1 * pair A f (origin A d) (dest A d) else 0) +
    separated A f d e + separated A f e d

theorem read_cut (hf : 0 ≤ f) (d e : Arc E) :
    Valued ((along forget (mark (multiplicity e) (mark (multiplicity d)
      (directed A f)))).read (vacuum A f)) (directCost A f d e) := by
  rw [cut_twice, add_read, add_read, directCost]
  refine ((Valued.add ?_ (read_orderedCut A hf d e))).add (read_orderedCut A hf e d)
  split_ifs
  · exact read_sameCut A hf d
  · exact Valued.zero

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
