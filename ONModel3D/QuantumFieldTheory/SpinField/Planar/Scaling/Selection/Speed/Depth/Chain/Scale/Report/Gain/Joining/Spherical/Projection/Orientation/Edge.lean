module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same midpoint offsets on both halves, preserving the
uniform close-parent bound in the oriented chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

variable {n b m : ℕ} {μ c : ℝ}


open Tower

variable {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K C D κ γ a τ : ℝ}
    {x : Sheet W k (n*b)} {y : Sheet W k n}
    {A : x.V →L[ℝ] y.V} {T : Point 2 → W →L[ℝ] W}
    {f : Tower.Kernel W E b γ c C}


variable {z : Z → Space} {p : Choice b c κ}

theorem Rule.fold (h : Rule x y A μ f.T) (p : Choice b c κ) (v : Cell n → ↥p.S → E) :
    A (x.c.put x.G x.u (place (p.pick n) (fun u i => f.s (v u i)))) =
      y.c.put y.G y.u fun u => ∑ i : ↥p.S,
        (f.w (offset μ u (u.child i.val))).A (f.L (v u i)) := by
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
  rw [he,h u i.val,(f.w _).low]

def Rule.edge (h : Rule x y A μ f.T) (g : Guide f k K μ D τ a z p)
    (hc : c/n ≤ a) :
    Edge (x.site g.baseCost g.unit τ a z) (y.site g.baseCost g.unit τ a z)
      f.q f.s A ↥p.S where
  pick := p.pick n
  near l := p.weight g.radius g.rate g.cut hc (z l)
  L := f.L
  inverse v := (f.back v).trans (mul_le_mul_of_nonneg_right
    ((p.pays g.density f.one).trans (mul_le_mul_of_nonneg_left g.weight (Nat.cast_nonneg _)))
    (norm_nonneg _))
  moved u i := (f.w (offset μ u (u.child i.val))).A
  cost u i := (f.w (offset μ u (u.child i.val))).cost.trans ((le_max_left ..).trans g.weight)
  close u i := f.close _ ((near g.magnify u i.val g.span (p.close u i)).trans
    (by linarith [g.span]))
  step := h.fold p

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
