module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Vacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one enumeration for both vacuum extraction and its
pressure. The linear estimate is independent of the operating radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

namespace Vacuum

structure Parameters (N : g.X → Finset g.X) (D R C L : ℝ) : Prop where
  radius : 0 < R
  contact : ∀ x, (N x).card * (2*(D*(5*R))) ≤ 1
  smooth : Cauchy.price R (3/2*(D*(5*R))) ≤ C
  slope : 15*D ≤ L

variable (v : Vacuum g c a ι d N D) (p : Parameters (g := g) N D R C L)

def field (v : Vacuum g c a ι d N D) (p : Parameters (g := g) N D R C L) :
    Layer.ScalarField g R C L where
  E := ↥(c.space ℂ G)
  ι := ι
  contract := v.contract
  a x i := (scalar c a (ι x) i).re
  weight := scalar c a
  cells := univ
  N := N
  d := d
  B := D*(5*R)
  rank := (Logarithm.enumerate g.S).choose
  separate := (Logarithm.enumerate g.S).choose_spec
  radius := p.radius
  volume := card_univ.trans_le v.volume
  occupied := by
    intro s hs
    obtain ⟨x,hx⟩ := c.active s (v.live.symm ▸ hs)
    exact ⟨x,mem_univ _,hx⟩
  nonneg := mul_nonneg v.nonneg (mul_nonneg (by norm_num) p.radius.le)
  restriction x _ := v.restrict x
  even x := by rw [v.invariant]
  zero := by
    funext s
    simp [scalar]
  analytic i _ z _ := scalar_analytic c a i z
  small z hz := by
    rw [← v.live]
    exact small v.nonneg le_rfl v.priced v.size v.adjacent p.contact z hz
  smooth := p.smooth
  slope := by
    refine le_trans (le_of_eq ?_) p.slope
    have := p.radius
    field_simp
    ring

end Vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
