module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Shape

/-!
# Folding the remaining families across one coordinate plane

The mirror preserves every other coordinate. All later face locations
and all remaining margins are therefore unchanged. Only the number
of pieces and the outer radius multiplier grow.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

def regroup (K : Type) (d : ℕ) :
    Panel (K ⊕ K) d ≃ Panel K d ⊕ Panel K d :=
  Equiv.sumProdDistrib K K (Axes d × Bool)

def merge (P : Family (Panel K i.val)) (t : ℤ) : Family (Panel (K ⊕ K) (i.val+1)) :=
  ((tailGroup P).doubled i t).sub (regroup K _)

theorem mean_merge [Fintype K] (P : Family (Panel K i.val)) (t : ℤ)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Observable) :
    (merge P t).mean ν f = ((tailGroup P).doubled i t).mean ν f := by
  simp only [merge, Family.mean, Family.value_sub]

variable {P : Family (Panel K i.val)}

theorem merge_source {u : Panel (K ⊕ K) (i.val+1)} {x : Site} {t : ℤ}
    (hx : x ∈ (merge P t).sites u) :
    ∃ (a : K) (y : Site), y ∈ (tailGroup P).sites (a, u.2) ∧
      ∀ j : Fin 3, i < j → x j = y j := by
  rcases u with ⟨a|a, b⟩
  · exact ⟨a, x, hx, fun _ _ => rfl⟩
  · change x ∈ ((tailGroup P).sites (a,b)).image ((Normal.axis i).mirror t) at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨a, y, hy, ?_⟩
    intro j hj
    rw [Normal.axis_mirror, QFTInfra.LatticeMaximalCorrelation.axisReflection,
      Function.update_of_ne hj.ne']

theorem Shape.merge (h : Shape P L n k m) (a : Scale n k m) :
    Shape (Fold.merge P (plane k m)) (L+8) n k m := by
  constructor
  · have hc : ((tailGroup P).doubled i (plane k m)).Good (L+8) n m :=
      (good_tail h.good).copies (cubic_axis i) a.plane_le (.inl h.tail_high)
    exact Family.Good.sub hc (regroup K _).injective
  · intro u j x hx
    obtain ⟨b, y, hy, he⟩ := merge_source hx
    rw [he j.val j.property]
    exact h.pos b ⟨j.val, Nat.le_of_succ_le j.property⟩ y hy
  · intro u j x hx
    obtain ⟨b, y, hy, he⟩ := merge_source hx
    rw [he j.val j.property]
    exact h.neg b ⟨j.val, Nat.le_of_succ_le j.property⟩ y hy
  · intro u x hx j hj hlt
    obtain ⟨b, y, hy, he⟩ := merge_source hx
    rw [he j hj]
    exact h.prev (later i (b,u.2)) y hy j (Nat.le_of_succ_le hj) hlt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
