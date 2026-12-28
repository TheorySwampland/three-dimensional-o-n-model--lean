module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Cancel

/-!
# Ordered derivative arrays and collisions

The first rigid direction acts on the table function first. On
different sensors the derivatives commute. A second occurrence of the
same sensor introduces a bracket when the order is reversed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {α : Type*}

/-- Only ordered derivatives with at most one repeated pair are used.
The two indices differentiating a total motion are distinct. -/
structure Ordered (D : Table α) where
  double : α → α → Label → Label → ℝ
  triple : α → α → α → Label → Label → Label → ℝ
  double_off : ∀ i j, i ≠ j → ∀ a b,
    double i j a b = D.pairAt i j (probe a) (probe b)
  triple_off : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c,
    triple i j k a b c = D.tripleAt i j k (probe a) (probe b) (probe c)
  double_same : ∀ j a b,
    double j j b a - double j j a b = D.read j (bracket (probe a) (probe b))
  triple_left : ∀ j k, j ≠ k → ∀ a b c,
    triple j j k b a c - triple j j k a b c =
      D.pairAt j k (bracket (probe a) (probe b)) (probe c)
  triple_right : ∀ j k, j ≠ k → ∀ a b c,
    triple k j k c b a - triple k j k a b c =
      D.pairAt j k (probe b) (bracket (probe a) (probe c))

namespace Table

variable (D : Table α)

theorem pairAt_swap (i j : α) (X Y : Motion) :
    D.pairAt j i Y X = D.pairAt i j X Y := by
  rw [pairAt, pairAt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D.swap i j a b, mul_comm (value (D.test j b) Y)]

theorem tripleAt_swap (i j k : α) (X Y Z : Motion) :
    D.tripleAt j i k Y X Z = D.tripleAt i j k X Y Z := by
  rw [tripleAt, tripleAt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [D.exchange i j k a b c, mul_comm (value (D.test j b) Y)]

theorem tripleAt_cycle (i j k : α) (X Y Z : Motion) :
    D.tripleAt j k i Y Z X = D.tripleAt i j k X Y Z := by
  rw [tripleAt, tripleAt, Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [D.cycle i j k a b c]
  ring

theorem tripleAt_outer (i j k : α) (X Y Z : Motion) :
    D.tripleAt k j i Z Y X = D.tripleAt i j k X Y Z := by
  rw [D.tripleAt_swap j k i Y Z X, D.tripleAt_cycle i j k X Y Z]

end Table

namespace Ordered
variable [Fintype α] {D : Table α} (U : Ordered D)

/-- One derivative of the total rigid motion, in fixed axes. -/
def totalPair (j : α) (a b : Label) : ℝ :=
  ∑ i, U.double i j a b

/-- Two derivatives at different sites of the total rigid motion. -/
def totalTriple (j k : α) (a b c : Label) : ℝ :=
  ∑ i, U.triple i j k a b c

private theorem double_sum (j : α) (a b : Label) :
    (∑ i, D.pairAt i j (probe a) (probe b)) - U.totalPair j a b =
      D.pairAt j j (probe a) (probe b) - U.double j j a b := by
  rw [totalPair, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun i _ hi =>
    sub_eq_zero.mpr (U.double_off i j hi a b).symm

private theorem triple_sum (j k : α) (hj : j ≠ k) (a b c : Label) :
    (∑ i, D.tripleAt i j k (probe a) (probe b) (probe c)) - U.totalTriple j k a b c =
      D.tripleAt j j k (probe a) (probe b) (probe c) - U.triple j j k a b c +
      (D.tripleAt k j k (probe a) (probe b) (probe c) - U.triple k j k a b c) := by
  classical
  rw [totalTriple, ← Finset.sum_sub_distrib]
  let f (i : α) := D.tripleAt i j k (probe a) (probe b) (probe c) - U.triple i j k a b c
  have he : (∑ i, f i) = ∑ i ∈ ({j, k} : Finset α), f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact sub_eq_zero.mpr (U.triple_off i j k hi.1 hi.2 hj a b c).symm
  rw [Finset.sum_pair hj] at he
  exact he

theorem pair_defect (j : α) {T : PairForm} (h : PairChain T) :
    D.defectPair j T = ∑ a, ∑ b, T (probe a) (probe b) * U.totalPair j a b := by
  have hs (a b : Label) :
      D.pairRow j a b - U.totalPair j a b =
      D.pairAt j j (probe a) (probe b) - (U.double j j a b + U.double j j b a) / 2 := by
    unfold Table.pairRow
    linear_combination U.double_sum j a b + U.double_same j a b / 2
  rw [D.pair_defect j h, ← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, hs]
  apply h.cancel
  intro a b
  rw [D.pairAt_swap j j (probe a) (probe b), add_comm (U.double j j b a)]

theorem triple_defect (j k : α) (hj : j ≠ k) {T : TripleForm} (h : TripleChain T) :
    D.defectTriple j k T =
      ∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) * U.totalTriple j k a b c := by
  let L (a b c : Label) := D.tripleAt j j k (probe a) (probe b) (probe c) -
    (U.triple j j k a b c + U.triple j j k b a c) / 2
  let R (a b c : Label) := D.tripleAt k j k (probe a) (probe b) (probe c) -
    (U.triple k j k a b c + U.triple k j k c b a) / 2
  let S (a b c : Label) := (D.pairAt j k (probe c) (bracket (probe a) (probe b)) +
    D.pairAt j k (probe b) (bracket (probe a) (probe c))) / 2
  have hs (a b c : Label) :
      D.tripleRow j k a b c - U.totalTriple j k a b c = L a b c + R a b c + S a b c := by
    unfold Table.tripleRow L R S
    linear_combination U.triple_sum j k hj a b c +
      U.triple_left j k hj a b c / 2 + U.triple_right j k hj a b c / 2
  have hl (a b c : Label) : L b a c = L a b c := by
    unfold L
    rw [D.tripleAt_swap j j k (probe a) (probe b) (probe c), add_comm (U.triple j j k b a c)]
  have hr (a b c : Label) : R c b a = R a b c := by
    unfold R
    rw [D.tripleAt_outer k j k (probe a) (probe b) (probe c), add_comm (U.triple k j k c b a)]
  have ht (a b c : Label) : S a c b = S a b c := by
    unfold S
    rw [add_comm (D.pairAt _ _ _ _)]
  rw [D.triple_defect j k h, ← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, hs, mul_add, Finset.sum_add_distrib,
    h.cancel_left hl, h.cancel_outer hr, h.cancel_right ht, zero_add]

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
