module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Entry
import Mathlib.Tactic.Positivity

/-! The projected pair has a bounded low chart and the same
small-shift discrepancy as the ordinary operator. -/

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

variable {p : W →L[ℝ] E} {q : W →L[ℝ] J} {s : J →L[ℝ] W} {o : E →L[ℝ] W}
    (u : Entry G p s R) (v : Entry G o (p.comp s) R)

def estimateCost (a : Projection.Section E V) (b : Projection.Section U J)
    (S : U →L[ℝ] E) (K R : ℝ) :=
  max 1 (max (R*K*R) (R*incident a b S K))

def layer (w : Tracks P S L T D K r) (hr : 0 ≤ r)
    (hf : a.Fits b P) (h : ∀ x, P (S x) = x)
    (hz : ∀ x, q x = 0 → P (p x) = 0)
    (hs : ∀ y, p (s y) = a.push (a.insert b S y))
    (hq : ∀ y, q (s y) = y)
    (A : J ≃L[ℝ] J) (hA : ∀ y, L (b.push y) = b.push (A y))
    (hi : r*‖A.symm.toContinuousLinearMap‖ ≤ 1) :
    First.Layer (pass u v D) (coordinate q) (insert s) A (estimateCost a b S K R) r where
  A := Tracks.shape (pass u v D) s A
  read := retract _ _ hq
  low := by
    intro y
    change pass u v D (insert s y) = pass u v D (insert s (A.symm (A y)))
    rw [A.symm_apply_apply]
  cost := by
    refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left ..)) fun y => ?_
    have he := pass_low u v w hr hf h hs A hA hi (A.symm y)
    rw [A.apply_symm_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (norm_nonneg _))
  high := by
    intro x hx
    exact (pass_high u v w hr hz x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_right ..)) hr) (norm_nonneg _))

theorem shape_read (w : Tracks P S L T D K r)
    (A : J ≃L[ℝ] J) (Y : J →L[ℝ] W)
    (hy : ∀ y, o (T (p (s y))) = Y (A y)) :
    (coordinate q).comp (Tracks.shape (pass u v D) s A) = q.comp Y := by
  apply ContinuousLinearMap.ext
  intro y
  change q (pass u v D (pure (s (A.symm y)))).1.1 = q (Y y)
  rw [pass_reg u v _ w (u.rep _),hy,A.apply_symm_apply]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
