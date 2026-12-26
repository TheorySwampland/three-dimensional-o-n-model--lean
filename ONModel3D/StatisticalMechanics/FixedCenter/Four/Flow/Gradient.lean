module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Update
import Mathlib.Tactic

/-! The pressure gradient splits into the two radial velocity fields.
The second plane is absent from the gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Function Filter
open Leaf (Side)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) (q : Base N V E)
    {s : ℝ} {x : Space E} (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true))

include hs hT

theorem gradient_true (i : Side E) (l : Fin 2) :
    Ito.grad (pressure G t q) s x (axis i l) = part (unit G q s x i) l *
      Leaf.partialD (Leaf.gain G.u G.v (G.amp q true) t s) (G.T q s x true) i := by
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  have hd := (hi.regular_pressure t).coordinate (axis i l)
  have hr := radial_derivative G q (hT i) l
    (Leaf.partial_gain G.u G.v (amp_nonneg G q) t hs hT i).self
  exact (hd.unique hr).trans (mul_comm _ _)

theorem gradient_false (i : Side E) (l : Fin 2) :
    Ito.grad (pressure G t q) s x ((i,false),l) = 0 := by
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  have hd := (hi.regular_pressure t).coordinate ((i,false),l)
  refine hd.unique ?_
  change HasDerivAt (fun r => Leaf.gain G.u G.v (G.amp q true) t s
    (G.T q s (update x ((i,false),l) r) true)) 0 _
  simp_rw [update_false]
  exact hasDerivAt_const _ _

theorem gradient_eq (j : Index E) :
    Ito.grad (pressure G t q) s x j - backward G t q s x j = forward G t q s x j := by
  rcases j with ⟨⟨i,_|_⟩,l⟩
  · rw [gradient_false G t q hs hT]
    exact sub_zero _
  rw [gradient_true G t q hs hT, Leaf.gradient G.u G.v (amp_nonneg G q) t hs hT]
  simp only [forward, backward, lift, ↓reduceIte, mul_add, add_sub_cancel_right]

omit hs hT in
theorem Inside.regular_gradient {G : Graph N V E} {p : Event N V E}
    (h : Inside G p) (t : E → ℝ) (j : Index E) :
    RegularAt (fun q z => Ito.grad (pressure G t q) z.1 z.2 j) p := by
  refine ((h.regular_forward t j).add (h.regular_backward t j)).congr ?_
  filter_upwards [h.nearby] with z hz
  exact (sub_eq_iff_eq_add.mp (gradient_eq G t z.1 hz.1 hz.2 j)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
