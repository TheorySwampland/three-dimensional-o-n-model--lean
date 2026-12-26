module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Order

/-! Separate a distinguished mark from sums over all choices of positions.
The same formula applies to the fine cells of the tubes and to their lattice windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open Tube (places mem_places)
open scoped Classical ENNReal Topology

variable {V X : Type} [Fintype V] [DecidableEq X]

theorem split_places [DecidableEq V] {M : Type*} [AddCommMonoid M] (S : Finset X) (r : V) (f : X → (V → X) → M) :
    ∑ x ∈ Fintype.piFinset (fun _ : V => S), f (x r) x =
      ∑ y ∈ S, ∑ x ∈ places (fun _ => S) (univ.erase r) (fun _ => y), f y x := by
  rw [← sum_fiberwise_of_maps_to (g := fun x : V → X => x r) (t := S)
    (fun x hx => Fintype.mem_piFinset.mp hx r)]
  refine sum_congr rfl fun y hy => ?_
  have he : (Fintype.piFinset (fun _ : V => S)).filter (fun x => x r = y) =
      places (fun _ => S) (univ.erase r) (fun _ => y) := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, mem_places]
    constructor
    · rintro ⟨h1, h2⟩ v
      exact ⟨fun _ => h1 v, fun h => by rw [show v = r by simpa using h, h2]⟩
    · intro h
      have hr := (h r).2 (by simp)
      refine ⟨fun v => ?_, hr⟩
      by_cases hv : v = r
      · rwa [hv, hr]
      · exact (h v).1 (by simp [hv])
  refine sum_congr he fun x hx => ?_
  have hxy : x r = y := (mem_places.mp hx r).2 (by simp)
  rw [hxy]

theorem prod_places [DecidableEq V] (s : V → Finset X) (r : V) (x : X) (f : V → X → ℝ) :
    ∏ v ∈ univ.erase r, ∑ y ∈ s v, f v y =
      ∑ z ∈ places s (univ.erase r) (fun _ => x), ∏ v ∈ univ.erase r, f v (z v) := by
  let A := univ.erase r
  let S (v : V) := if v ∈ A then s v else {x}
  let F (v : V) (y : X) := if v ∈ A then f v y else 1
  have h1 : ∏ v ∈ univ.erase r, ∑ y ∈ s v, f v y = ∏ v, ∑ y ∈ S v, F v y := by
    rw [← mul_prod_erase _ (fun v => ∑ y ∈ S v, F v y) (mem_univ r)]
    have hr : ∑ y ∈ S r, F r y = 1 := by simp [S, F, A]
    rw [hr, one_mul]
    exact prod_congr rfl fun v hv => by simp only [S, F, A, hv, ite_true]
  rw [h1, prod_univ_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_prod_erase _ (fun v => F v (z v)) (mem_univ r)]
  have hr : F r (z r) = 1 := by simp [F, A]
  rw [hr, one_mul]
  exact prod_congr rfl fun v hv => ite_eq_left hv

theorem prod_spots (g : ℕ) (d : V → ℕ) (r : V) (x : Cell) (f : V → Cell → ℝ) :
    ∏ v ∈ univ.erase r, ∑ y ∈ tube g (d v) x, f v y =
      ∑ z ∈ spots g d r x, ∏ v ∈ univ.erase r, f v (z v) :=
  prod_places (fun v => tube g (d v) x) r x f

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
