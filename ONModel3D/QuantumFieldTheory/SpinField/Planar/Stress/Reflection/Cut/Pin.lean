module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Lattice

/-!
# The pinned partition function in spin coordinates

The pinning factor is intrinsic to the free component. In particular,
it is unchanged both by extending the ambient volume and by translating
the full component with its two sets of pins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {Ω D S T : Finset Site}

def clamp (D S T : Finset Site) (a : Circle) (η : Pattern 2 D) : Pattern 2 D :=
  fun i => if i.val ∈ S then XY.axis else if i.val ∈ T then XY.point.symm a else η i

theorem continuous_clamp (D S T : Finset Site) (a : Circle) :
    Continuous (clamp D S T a) := by
  refine continuous_pi fun i => ?_
  by_cases hs : i.val ∈ S
  · simp only [clamp, ite_eq_left hs]
    exact continuous_const
  by_cases ht : i.val ∈ T
  · simp only [clamp, ite_eq_right hs, ite_eq_left ht]
    exact continuous_const
  · simp only [clamp, ite_eq_right hs, ite_eq_right ht]
    exact continuous_apply i

def partition (β : ℝ) (D S T : Finset Site) (a : Circle) : ℝ :=
  ∫ η, ONModel3D.weight β D 0 (clamp D S T a η) ∂reference 2 D

def Cost (β : ℝ) (D S T : Finset Site) (C : ℝ) : Prop :=
  partition β D S T 1 ≤ C * partition β D S T quarter

theorem fixAngles_eq (a : ↥Ω → Circle) (t : Circle)
    (ha : ∀ i ∈ region Ω S, a i = 1) (hb : ∀ i ∈ region Ω T, a i = t)
    (η : Pattern 2 Ω) :
    fixAngles (region Ω S ∪ region Ω T) a (XY.points ↥Ω η) =
      XY.points ↥Ω (clamp Ω S T t η) := by
  funext i
  change (if i ∈ region Ω S ∪ region Ω T then a i else XY.point (η i)) =
    XY.point (clamp Ω S T t η i)
  by_cases hs : i.val ∈ S
  · simp [clamp, hs, ha i (mem_region.mpr hs)]
  by_cases ht : i.val ∈ T
  · simp [clamp, hs, ht, hb i (mem_region.mpr ht)]
  · simp [clamp, hs, ht]

theorem pinned_eq (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) (a : ↥Ω → Circle) (t : Circle)
    (ha : ∀ i ∈ region Ω S, a i = 1) (hb : ∀ i ∈ region Ω T, a i = t) :
    pinned (region Ω S ∪ region Ω T) (induced β o D) a = partition β D S T t := by
  rw [pinned, ← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  have hc : Continuous fun η => ONModel3D.weight β D 0 (clamp D S T t η) :=
    (continuous_weight β D 0).comp (continuous_clamp D S T t)
  refine Eq.trans ?_ (XY.integral_restrict_reference h hc)
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [fixAngles_eq a t ha hb, induced_weight β o h]
  rfl

theorem Cost.pinBound {β C : ℝ} (hc : Cost β D S T C) (o : ↥Ω) (h : D ⊆ Ω) :
    PinBound (induced β o D) (region Ω S) (region Ω T) C := by
  intro a ha hb
  rw [pinned_eq β o h 1 1 (fun _ _ => rfl) (fun _ _ => rfl), pinned_eq β o h a quarter ha hb]
  exact hc

theorem clamp_move (x : Site) (D S T : Finset Site) (a : Circle) (η : Pattern 2 D) :
    clamp (move x D) (move x S) (move x T) a (movePattern 2 x D η) =
      movePattern 2 x D (clamp D S T a η) := by
  funext j
  obtain ⟨i, rfl⟩ := (moveIndex x D).surjective j
  simp only [clamp, movePattern_apply, show (moveIndex x D i).val = x + i.val from rfl,
    mem_move]

theorem partition_move (β : ℝ) (x : Site) (D S T : Finset Site) (a : Circle) :
    partition β (move x D) (move x S) (move x T) a = partition β D S T a := by
  rw [partition, ← integral_movePattern x D, partition]
  simp only [clamp_move, XY.free_weight_move]

theorem Cost.move_by {β C : ℝ} (hc : Cost β D S T C) (x : Site) :
    Cost β (move x D) (move x S) (move x T) C := by
  simpa only [Cost, partition_move] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
