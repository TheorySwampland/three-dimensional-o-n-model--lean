module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Clock

/-! The sums over lattice sites of a marked circle can be read on the times of
one path rooted at any of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open Tube (places mem_places)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} [Fintype V] {m : ℕ} (B : Board m)

/-- A circle with the root at the mark r, in a prescribed family of cells. -/
def Board.cycle (r : V) (z : V → Cell) :=
  ∑ y ∈ B.sites, B.cost (z r) y *
    ∫ t, ∏ v ∈ univ.erase r, B.spent (z v) t ∂B.kernel y

theorem Board.cycle_sites (r : V) (z : V → Cell) : B.cycle r z =
    ∑ x ∈ Fintype.piFinset (fun _ : V => B.sites),
      (∏ v, B.cost (z v) (x v)) * ∫ t, ∏ v ∈ univ.erase r, time (x v) t ∂B.kernel (x r) := by
  rw [split_places B.sites r (fun y x => (∏ v, B.cost (z v) (x v)) *
    ∫ t, ∏ v ∈ univ.erase r, time (x v) t ∂B.kernel y)]
  refine sum_congr rfl fun y _ => ?_
  let A := places (fun _ => B.sites) (univ.erase r) fun _ => y
  let F (x : V → Site) (t : Clock m) := ∏ v ∈ univ.erase r, B.cost (z v) (x v) * time (x v) t
  have hi (x : V → Site) : Integrable (F x) (B.kernel y) := by
    have hc : Continuous (F x) :=
      continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_time _)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 (t : Clock m) : ∏ v ∈ univ.erase r, B.spent (z v) t = ∑ x ∈ A, F x t :=
    prod_places _ r y (fun v s => B.cost (z v) s * time s t)
  simp_rw [h1]
  rw [integral_finsetSum _ fun x _ => hi x, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hr : x r = y := (mem_places.mp hx r).2 (by simp)
  rw [← mul_prod_erase _ (fun v => B.cost (z v) (x v)) (mem_univ r), hr, mul_assoc]
  simp only [F, prod_mul_distrib, integral_const_mul]

theorem cell_cycle [Nontrivial V] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R m g : ℕ) (e : V ≃ Fin (Fintype.card V)) (z : V → Cell) (r : V) :
    circle (Duration.cellMass h i j D R m g V e) z = (board h hij D R m g).cycle r z := by
  rw [Board.cycle_sites, circle]
  simp only [Duration.cellMass]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← sum_div, board_load h hij D R m g e x r]
  dsimp only [board, cost]
  simp only [prod_div_distrib, prod_const, card_univ]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
