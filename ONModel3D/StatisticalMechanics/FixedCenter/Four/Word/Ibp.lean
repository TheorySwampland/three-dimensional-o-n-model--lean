module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Reduction

/-! Integration by parts for the two primary words, in terms of the two shifted families alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open Finset

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : Link E → ℝ} {b : Side E → ℝ}

theorem primary_ibp (G : Graph N V E) (p : Bool) (hA : ∀ a, 0 ≤ A a)
    (hb : ∀ j, 0 ≤ b j) (i : Side E) :
    let Q := auxiliary (graph G) (primary G p) A b
    Q (primary G p i) ≤ (∑ j ∈ near G p i,
      A (true, Leaf.k j) / 2 * (Q (shifted G p false j) + Q (shifted G p true j))) +
        ∑ j ∈ near G p i, b j := by
  intro Q
  let f (a : Link E) := A a / 2 *
    (Q (primary G p i / graph G a) + Q (primary G p i * graph G a))
  have h := auxiliary_ibp (graph G) (primary G p) hA hb
    (graph_degree G p i) (primary_degree G p i) (primary_self G p i) (by norm_num)
  rw [flag_sum] at h
  refine h.trans_eq (congrArg (· + _) ?_)
  refine Eq.trans ?_ ((edge_sum G p i f).trans ?_)
  · exact sum_congr rfl fun a _ => by unfold f Q; ring
  refine sum_congr rfl fun j hj => ?_
  unfold f
  rw [primary_eq (mem_near.mp hj)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
