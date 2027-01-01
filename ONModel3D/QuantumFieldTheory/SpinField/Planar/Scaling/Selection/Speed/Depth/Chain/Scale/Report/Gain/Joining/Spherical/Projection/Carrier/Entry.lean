module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Loss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A projection between ordinary fields lifts to a projection
between pairs of charts. There is flexibility in the two picture
components, for instance to subtract the graph of a vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable {J W : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : E →L[ℝ] U} {S : U →L[ℝ] E} {L : U →L[ℝ] U} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r R : ℝ}
    {a : Projection.Section E V} {b : Projection.Section U J}

structure Entry (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : W →L[ℝ] E) (s : J →L[ℝ] W) (R : ℝ) where
  run : State W G →L[ℝ] State E G
  bound : ‖run‖ ≤ R
  reg : ∀ x : State W G, (run x).1.1 = p x.1.1
  rep : ∀ y, run (pure (s y)) = pure (p (s y))

variable {p : W →L[ℝ] E} {q : W →L[ℝ] J} {s : J →L[ℝ] W} {o : E →L[ℝ] W}
    (u : Entry G p s R) (v : Entry G o (p.comp s) R)

def pass (D : State E G →L[ℝ] State E G) := v.run.comp (D.comp u.run)

theorem pass_reg (x : W) (w : Tracks P S L T D K r)
    (hu : u.run (pure x) = pure (p x)) :
    (pass u v D (pure x)).1.1 = o (T (p x)) := by
  rw [pass,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hu,v.reg,w.pure_read]

theorem pass_high (w : Tracks P S L T D K r) (hr : 0 ≤ r)
    (hz : ∀ x, q x = 0 → P (p x) = 0)
    (x : State W G) (hx : q x.1.1 = 0) :
    ‖pass u v D x‖ ≤ R*K*R*r*‖x‖ := by
  have hR := (norm_nonneg _).trans u.bound
  have hK := w.nonneg
  have hh := w.high (u.run x) (by rw [u.reg]; exact hz _ hx)
  refine (v.run.le_of_opNorm_le v.bound _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (u.run.le_of_opNorm_le u.bound x) (by positivity))) hR).trans_eq ?_
  ring

theorem pass_low (w : Tracks P S L T D K r) (hr : 0 ≤ r)
    (hf : a.Fits b P) (h : ∀ x, P (S x) = x)
    (hs : ∀ y, p (s y) = a.push (a.insert b S y))
    (A : J ≃L[ℝ] J) (hA : ∀ y, L (b.push y) = b.push (A y))
    (hi : r*‖A.symm.toContinuousLinearMap‖ ≤ 1) (y : J) :
    ‖pass u v D (pure (s y))‖ ≤ R*incident a b S K*‖A y‖ := by
  rw [pass,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,u.rep,hs,mul_assoc R]
  exact (v.run.le_of_opNorm_le v.bound _).trans
    (mul_le_mul_of_nonneg_left (w.representative hf h hr A hA hi y) ((norm_nonneg _).trans v.bound))

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
