module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factor the density into the first-layer radial law and a residual
factor depending only on the fixed data. The factor of the radius in
the planar area element becomes the logarithm in the leaf density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side Vertex Pos)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def rest (s : ℝ) (q : Background N V E) (U : Side E → ℝ) (e : E) :=
  G.exterior q.1 e - (q.2 (e,false)^2 / (2*G.β) +
    (∑ o, (U (e,o)^2 + 1) / (2*s)) + ∑ o, s * amp G q false (e,o) ^ 2 / 2) -
      q.2 (e,true)^2 / (2*G.β)

def branch (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  -((T i ^ 2 + 1) / (2*s)) - s * α i ^ 2 / 2

theorem cost_edge (s : ℝ) (q : Background N V E) (U T : Side E → ℝ) (e : E) :
    G.radialCost s (fill q U T) e =
      rest G s q U e + ∑ o, branch (amp G q true) s T (e,o) := by
  simp only [Graph.radialCost, Fintype.sum_bool, Graph.α, fill, joinRight, Bool.false_eq_true,
    ↓reduceIte, rest, branch, amp]
  ring

theorem cost_split [Fintype E] (s : ℝ) (q : Background N V E) (U T : Side E → ℝ) :
    (∑ e, G.radialCost s (fill q U T) e) =
      (∑ e, rest G s q U e) + ∑ i, branch (amp G q true) s T i := by
  simp only [cost_edge, sum_add_distrib]
  rw [Fintype.sum_prod_type]

variable [Fintype E] {s : ℝ} {T : Side E → ℝ}

theorem area_branch (α : Side E → ℝ) (hs : 0 < s) (ht : Pos T) :
    area T * Real.exp (∑ i, branch α s T i) =
      (2 * Real.pi * s) ^ Fintype.card (Side E) *
        Real.exp (∑ i, Leaf.logRadial (α i) s (T i)) := by
  rw [area, Real.exp_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : Leaf.logRadial (α i) s (T i) = Real.log (T i / s) + branch α s T i := by
    unfold Leaf.logRadial branch
    ring
  rw [he, Real.exp_add, Real.exp_log (div_pos (ht i) hs)]
  field_simp

variable [Fintype V]

def outer (s : ℝ) (q : Background N V E) (U : Side E → ℝ) :=
  G.prefactor s * Real.exp (∑ e, rest G s q U e) *
    (2 * Real.pi * s) ^ Fintype.card (Side E)

theorem prefactor_pos (hs : 0 < s) : 0 < G.prefactor s := by
  have hp := LeeYang.partition_pos G.continuous_H
  have hb := G.pos
  unfold Graph.prefactor
  positivity

theorem outer_pos (hs : 0 < s) (q : Background N V E) (U : Side E → ℝ) :
    0 < outer G s q U :=
  mul_pos (mul_pos (prefactor_pos G hs) (Real.exp_pos _))
    (pow_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hs) _)

theorem area_rho (hs : 0 < s) (q : Background N V E) (U : Side E → ℝ) (ht : Pos T) :
    area T * G.rho s (fill q U T) =
      outer G s q U * Real.exp (∑ i, Leaf.logRadial (amp G q true i) s (T i)) := by
  rw [Graph.rho, cost_split, Real.exp_add, outer, mul_assoc (G.prefactor _ * _),
    ← area_branch (amp G q true) hs ht]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
