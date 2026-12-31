module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! On the diagonal of the two heat parameters, the derivative
moves to the two smooth vectors. This takes place in the norm of
bounded continuous functions of the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open scoped BoundedContinuousFunction

variable (g : Germ R p κ) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H}

def row (z v : H) (k : κ) (a : ℝ) := table hR (g.op k a a) (z,v)

theorem row_apply (z v : H) (k : κ) (a : ℝ) (x : ℝ × ℂ) :
    row g hR z v k a x = matrix g z v k a x := rfl

include hT hsym in
theorem split (z v : H) (k : κ) {a s : ℝ} (ha : 0 < a) (hs : a < s) :
    table hR (g.op k a a) (p (s-a) z,p (s-a) v) = row g hR z v k s := by
  have hp := sub_pos.mpr hs
  have hr := g.right k ha ha hp.le
  have hl := g.left k ha (ha.trans hs) hp.le
  rw [sub_add_cancel] at hr hl
  apply BoundedContinuousFunction.ext
  intro x
  rw [table_apply,row,table_apply,hsym _ hp,hT _ hp.le,← hT _ hp.le (-x)]
  have he := DFunLike.congr_fun hr (R (-x) v)
  have he' := DFunLike.congr_fun hl (R (-x) v)
  simp only [mul_apply_eq_comp] at he he'
  rw [he,he']

include hc in
private theorem move_deriv (hv : v ∈ orbit (time R)) {a s : ℝ} (hs : a < s) :
    HasDerivAt (fun t => p (t-a) v) (-p (s-a) (energy (time R) v)) s := by
  have h₁ := (hc.derivative _ (sub_pos.mpr hs) v hv).scomp s ((hasDerivAt_id' s).sub_const a)
  rwa [one_smul] at h₁

include hT hc hsym in
theorem diagonal (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (k : κ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (row g hR z v k)
      (-row g hR z (energy (time R) v) k s + -row g hR (energy (time R) z) v k s) s := by
  have ha := half_pos hs
  have hs' := half_lt_self hs
  have hd := HasDerivAt.prodMk (move_deriv hc hz hs') (move_deriv hc hv hs')
  have hd' := ((bilinear hR (g.op k (s/2) (s/2))).hasFDerivAt _).comp_hasDerivAt s hd
  rw [IsBoundedBilinearMap.deriv_apply] at hd'
  dsimp only at hd'
  have hn₁ (z v : H) : table hR (g.op k (s/2) (s/2)) (z,-v) =
      -table hR (g.op k (s/2) (s/2)) (z,v) := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [_root_.neg_apply,table_apply,map_neg,inner_neg_right]
  have hn₂ (z v : H) : table hR (g.op k (s/2) (s/2)) (-z,v) =
      -table hR (g.op k (s/2) (s/2)) (z,v) := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [_root_.neg_apply,table_apply,inner_neg_left]
  rw [hn₁,hn₂,split g hR hT hsym _ _ k ha hs',split g hR hT hsym _ _ k ha hs'] at hd'
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs'] with t ht
  exact (split g hR hT hsym z v k ha ht).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
