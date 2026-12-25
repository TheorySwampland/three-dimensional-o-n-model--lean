module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Density
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Pass

/-! Permutation masses on a dyadic torus with a double label in each prescribed cell.
The window is sampled at spacing `1 / R`, with the units of `Chain.Paint`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {V : Type} [Fintype V]

/-- A finite approximation to the masses of `Selector.Fat.Soup`. The order of the marks used in
the circle expansion comes from the numbering `e`. -/
def cellMass (h : Threshold.BoundaryState β ν) (i j : Fin N) (D R k g : ℕ)
    (V : Type) [Fintype V] (e : V ≃ Fin (Fintype.card V)) (z : V → Fat.Cell)
    (σ : Equiv.Perm V) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : V => box ((4 * D + 1) * R)),
    (∏ v, Fat.bump g (z v) (Tensor.point R (x v)) / (R : ℝ) ^ 3) *
      (Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) / double i j ν R ^ Fintype.card V)

theorem cellMass_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (D R k g : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (z : V → Fat.Cell) (σ : Equiv.Perm V) :
    0 ≤ cellMass h i j D R k g V e z σ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => div_nonneg (Fat.bump_nonneg _ _ _) (by positivity))
    (div_nonneg (Circle.load_nonneg h hij _ _ _) (pow_nonneg ((Growth.profile h hij).double_pos R).le _))

theorem load_empty (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ) {n : ℕ}
    [IsEmpty (Fin n)] (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) : Circle.load h i j k x σ = 1 := by
  have hσ : σ = 1 := Equiv.ext fun v => isEmptyElim v
  rw [Circle.load, Circle.mass, hσ, Equiv.Perm.cycleFactorsFinset_one, Finset.card_empty, pow_zero,
    one_mul, Finset.univ_eq_empty, tour_empty, div_self (empty_pos hij _).ne']

theorem cellMass_empty (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (D R k g : ℕ)
    [IsEmpty V] (e : V ≃ Fin (Fintype.card V)) (z : V → Fat.Cell) (σ : Equiv.Perm V) :
    cellMass h i j D R k g V e z σ = 1 := by
  let _ : IsEmpty (Fin (Fintype.card V)) := ⟨fun v => isEmptyElim (e.symm v)⟩
  rw [cellMass, Fintype.piFinset_of_isEmpty, Fintype.sum_unique, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, load_empty h hij, Fintype.card_eq_zero, pow_zero, div_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
