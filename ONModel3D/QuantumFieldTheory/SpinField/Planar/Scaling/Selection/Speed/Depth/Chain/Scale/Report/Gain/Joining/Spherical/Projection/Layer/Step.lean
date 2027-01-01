module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Sheet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One choice of scales and sparse children works at every width.
The arbitrary fine width in the statements permits iteration along
the decreasing powers of a resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

structure Guide (f : Kernel W E b γ c C) (k K μ D τ a : ℝ) (z : Z → Space)
    (p : Choice b c κ) : Prop where
  base : 0 < b
  baseCost : 0 ≤ k
  unit : k ≤ K
  weight : K ≥ budget C κ
  high : k^2*C ≤ D
  density : 0 < κ
  span : 0 ≤ c
  magnify : 24 ≤ μ
  radius : 0 < a
  rate : 0 ≤ τ
  cut : τ ≤ log 2

variable {f : Kernel W E b γ c C} {z : Z → Space} {p : Choice b c κ}
    (g : Guide f k K μ D τ a z p)
    (r : ∀ n, Sheet W k n) (A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V)

namespace Guide

def site (n : ℕ) := (r n).site g.baseCost g.unit τ a z

def step {m n : ℕ} (e : m = n*b) : (r m).V →L[ℝ] (r n).V := e.symm ▸ A n

def edgeAt {m n : ℕ} (e : m = n*b)
    (law : Law f (r (n*b)) (r n) (A n) μ D) (hc : c/n ≤ a) :
    Edge (g.site r m) (g.site r n) f.q f.s (step r A e) ↥p.S := by
  subst m
  exact edge p g.density g.span g.magnify f.one g.weight
    (law.step.propagates g.baseCost g.unit _ _) f.w f.back f.close z
    (fun _ => rfl) (fun _ => rfl) g.radius g.rate g.cut hc

def nearby {m n : ℕ} (e : m = n*b) : Cell n → Finset (Cell m) :=
  e.symm ▸ around n b 2

theorem transfer {m n : ℕ} (e : m = n*b)
    (law : Law f (r (n*b)) (r n) (A n) μ D) (v : (r m).V)
    (hv : (g.site r m).Q f.q v = 0) :
    ∃ t : Move (r m).family (r n).family (nearby e) (D*(b:ℝ)^(-γ)),
      t.Transfers v (step r A e v) := by
  subst m
  have hb := g.base
  refine law.step.move f.w g.baseCost (zero_le_one.trans f.one) (by positivity)
    (mul_le_mul_of_nonneg_right g.high (by positivity)) ?_ law.multi v hv
  intro u i
  exact mem_filter.mpr ⟨mem_univ _,(Cell.child_dist u i
    (by norm_num : (0:ℝ) ≤ 1/2) (fun _ => offset_bound _)).trans_eq (by norm_num)⟩

end Guide

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
