module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Times

/-! The monomial identity on the finite board. Expanding both families of times
gives all placements of the marks, including those in touching cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open scoped Classical ENNReal Topology

variable {m k : ℕ} {V W : Type} [Fintype V] [Fintype W] (B : Board m)

theorem erase_sum [DecidableEq W] [DecidableEq (V ⊕ W)] (r : W) :
    (univ : Finset (V ⊕ W)).erase (.inr r) = (univ : Finset V).disjSum (univ.erase r) := by
  ext v
  cases v <;> simp

/-- The two sides of the circle. -/
def Board.parts (r : V) (r' : W) (x : Cell) (z : V → Cell) (z' : W → Cell) (t : Clock m) :=
  B.spent x t * ((∏ v ∈ univ.erase r, B.spent (z v) t) *
    ∏ v ∈ univ.erase r', B.spent (mirror (z' v)) t)

theorem Board.continuous_parts (r : V) (r' : W) (x : Cell) (z : V → Cell) (z' : W → Cell) :
    Continuous (B.parts r r' x z z') := (B.continuous_spent x).mul
  ((continuous_finsetProd _ fun _ _ => B.continuous_spent _).mul
    (continuous_finsetProd _ fun _ _ => B.continuous_spent _))

theorem Board.cycle_parts (r : V) (r' : W) (z : V → Cell) (z' : W → Cell) :
    B.cycle (.inr r') (Sum.elim z fun v => mirror (z' v)) = ∑ y ∈ B.sites,
      B.cost (mirror (z' r')) y * ∫ t, B.parts r r' (z r) z z' t ∂B.kernel y := by
  rw [Board.cycle]
  refine sum_congr rfl fun y _ => congrArg (B.cost (mirror (z' r')) y * ·) ?_
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [@erase_sum V W _ _ _ (fun a b => Classical.propDecidable (a = b)) r', prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Board.parts]
  rw [← mul_prod_erase _ _ (mem_univ r), mul_assoc]

/-- Expansion at fixed roots into the circles over the two sets of placements. -/
theorem Board.expand (w w' : Tag k) (α : ℝ) (g : ℕ) (q : Fin k → ℕ) (x x' : Cell) :
    ∑ y ∈ B.sites, B.cost (mirror x') y * ∫ t, B.spent x t *
      (record w (B.times α g q id x t) * record w' (B.times α g q mirror x' t)) ∂B.kernel y =
      ∑ z ∈ spots g (fun v => q (w.scale v)) w.root x,
      ∑ z' ∈ spots g (fun v => q (w'.scale v)) w'.root x',
        paces α q w.scale w.root w'.scale w'.root *
          B.cycle (.inr w'.root) (Sum.elim z fun v => mirror (z' v)) := by
  let S := spots g (fun v => q (w.scale v)) w.root x
  let S' := spots g (fun v => q (w'.scale v)) w'.root x'
  let c := paces α q w.scale w.root w'.scale w'.root
  let F (z z') (t : Clock m) := c * B.parts w.root w'.root x z z' t
  have he (t : Clock m) : B.spent x t *
      (record w (B.times α g q id x t) * record w' (B.times α g q mirror x' t)) =
      ∑ z ∈ S, ∑ z' ∈ S', F z z' t := by
    rw [B.record_eq, B.record_eq, sum_mul, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun z' _ => by simp only [F, c, paces, Board.parts, id]; ring
  have hi (y z z') : Integrable (F z z') (B.kernel y) :=
    ((B.continuous_parts _ _ _ _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have hj (y z) := integrable_finsetSum S' fun z' _ => hi y z z'
  have h1 (y) : B.cost (mirror x') y * ∫ t, B.spent x t *
      (record w (B.times α g q id x t) * record w' (B.times α g q mirror x' t)) ∂B.kernel y =
      ∑ z ∈ S, ∑ z' ∈ S', B.cost (mirror x') y * ∫ t, F z z' t ∂B.kernel y := by
    simp_rw [he]
    rw [integral_finsetSum _ fun z _ => hj y z, mul_sum]
    exact sum_congr rfl fun z _ => by rw [integral_finsetSum _ fun z' _ => hi y z z', mul_sum]
  rw [sum_congr rfl fun y _ => h1 y, sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z' hz' => ?_
  rw [B.cycle_parts w.root, (mem_spots.mp hz).1, (mem_spots.mp hz').1, mul_sum]
  exact sum_congr rfl fun y _ => by simp only [F, integral_const_mul, c]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
