module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Variable.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Retain the same low inverse and the same sparse set of children
in the presence of absolute-coordinate graph components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

open Projection.Orientation

namespace Variable

variable {n b m : ℕ} {μ c : ℝ}


open Tower

variable {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K C D κ γ a τ : ℝ}
    {x : Sheet W k (n*b)} {y : Sheet W k n}
    {A : x.V →L[ℝ] y.V} {T : Point 2 → W →L[ℝ] W}
    {f : Tower.Kernel W E b γ c C}


variable {z : Z → Space} {p : Choice b c κ}

variable (h : Rule x y A μ γ c C K f.q f.s f.T)

def Rule.moved (h : Rule x y A μ γ c C K f.q f.s f.T) (u : Cell n) (i : Cell.Digit b) :=
  (h.localMap u i).comp (f.s.comp f.L.symm.toContinuousLinearMap)

theorem Rule.low (u : Cell n) (i : Cell.Digit b) (v : E) :
    h.localMap u i (f.s v) = h.moved u i (f.L v) := by
  simp only [moved,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem Rule.project (u : Cell n) (i : Cell.Digit b) :
    f.q.comp (h.moved u i) = f.q.comp (f.w (offset μ u (u.child i))).A := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := f.L.surjective v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← h.low,← (f.w _).low,h.read]

theorem Rule.charge (hk : 0 ≤ K) (u : Cell n) (i : Cell.Digit b)
    (he : ‖offset μ u (u.child i)‖ ≤ c) : ‖h.moved u i‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun v => ?_
  have ht := (1-f.q.comp (f.w (offset μ u (u.child i))).A).le_of_opNorm_le (f.close _ he) v
  change ‖v - f.q ((f.w (offset μ u (u.child i))).A v)‖ ≤ 1/2 * ‖v‖ at ht
  have hu := norm_le_norm_sub_add (f.q ((f.w (offset μ u (u.child i))).A v)) v
  rw [norm_sub_rev] at hu
  obtain ⟨z,rfl⟩ := f.L.surjective v
  rw [← h.low]
  refine (h.cost u i he z).trans ?_
  rw [(f.w _).low]
  have hh := mul_le_mul_of_nonneg_left (hu.trans (add_le_add ht le_rfl)) hk
  linarith only [hh,mul_nonneg hk (norm_nonneg (f.L z))]

theorem Rule.fold (h : Rule x y A μ γ c C K f.q f.s f.T) (p : Choice b c κ) (v : Cell n → ↥p.S → E) :
    A (x.c.put x.G x.u (place (p.pick n) (fun u i => f.s (v u i)))) =
      y.c.put y.G y.u fun u => ∑ i : ↥p.S,
        h.moved u i.val (f.L (v u i)) := by
  let w := place (p.pick n) (fun u i => f.s (v u i))
  rw [x.c.put_apply,y.c.put_apply,map_sum,← Equiv.sum_comp (Cell.split n b),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  let g (i : Cell.Digit b) :=
    A (x.c.inject ℝ x.G {u.child i} (x.u.pack (u.child i) (w (u.child i))))
  have hz (i : Cell.Digit b) (_ : i ∈ univ) (hi : i ∉ p.S) : g i = 0 := by
    have he : u.child i ∉ Set.range (p.pick n) := by
      rintro ⟨⟨y,j⟩,hj⟩
      have he' : (y,j.val) = (u,i) := Cell.child_injective n b hj
      have he : j.val = i := congrArg Prod.snd he'
      exact hi (he ▸ j.property)
    unfold g w
    rw [place_off _ _ he,map_zero,map_zero,map_zero]
  change ∑ i, g i = _
  rw [← sum_subset (subset_univ p.S) hz,← sum_coe_sort,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : w (u.child i.val) = f.s (v u i) := place_on (p.pick n) _ u i
  unfold g
  rw [he,h.send u i.val,h.low]

def Rule.edge (h : Rule x y A μ γ c C K f.q f.s f.T) (g : Guide f k K μ D τ a z p)
    (hc : c/n ≤ a) :
    Edge (x.site g.baseCost g.unit τ a z) (y.site g.baseCost g.unit τ a z)
      f.q f.s A ↥p.S where
  pick := p.pick n
  near l := p.weight g.radius g.rate g.cut hc (z l)
  L := f.L
  inverse v := (f.back v).trans (mul_le_mul_of_nonneg_right
    ((p.pays g.density f.one).trans (mul_le_mul_of_nonneg_left g.weight (Nat.cast_nonneg _)))
    (norm_nonneg _))
  moved u i := h.moved u i.val
  cost u i := h.charge (g.baseCost.trans g.unit) u i.val
    ((near g.magnify u i.val g.span (p.close u i)).trans (by linarith [g.span]))
  close u i := by
    rw [h.project]
    exact f.close _ ((near g.magnify u i.val g.span (p.close u i)).trans (by linarith [g.span]))
  step := h.fold p

end Variable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
