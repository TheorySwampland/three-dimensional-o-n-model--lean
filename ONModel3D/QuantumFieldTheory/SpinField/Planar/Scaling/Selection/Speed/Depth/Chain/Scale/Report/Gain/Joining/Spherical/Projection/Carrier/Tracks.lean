module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Band
import Mathlib.Tactic.Positivity

/-! An estimate on the ordinary low representatives and an
estimate on the kernel suffice. The spherical realization need
only preserve the regular output on pure input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

structure Tracks (P : E →L[ℝ] U) (S : U →L[ℝ] E) (L : U →L[ℝ] U) (T : E →L[ℝ] E)
    (D : State E G →L[ℝ] State E G) (K r : ℝ) : Prop where
  nonneg : 0 ≤ K
  pure_read : ∀ x, (D (pure x)).1.1 = T x
  high : ∀ x : State E G, P x.1.1 = 0 → ‖D x‖ ≤ K*r*‖x‖
  low : ∀ y, ‖D (pure (S y))‖ ≤ K*‖L y‖

namespace Tracks

variable {P : E →L[ℝ] U} {S : U →L[ℝ] E} {L : U →L[ℝ] U} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r : ℝ}

def shape (D : State E G →L[ℝ] State E G) (S : U →L[ℝ] E) (A : U ≃L[ℝ] U) :=
  D.comp ((insert S).comp A.symm.toContinuousLinearMap)

def layer (A : U ≃L[ℝ] U) (hL : ∀ x, L x = A x) (h : ∀ x, P (S x) = x)
    (w : Tracks P S L T D K r) :
    First.Layer D (coordinate P) (insert S) A K r where
  A := shape D S A
  read := retract _ _ h
  low := by
    intro x
    change D (insert S x) = D (insert S (A.symm (A x)))
    rw [A.symm_apply_apply]
  cost := by
    refine ContinuousLinearMap.opNorm_le_bound _ w.nonneg fun x => ?_
    have he := w.low (A.symm x)
    rw [hL,A.apply_symm_apply] at he
    exact he
  high := w.high

theorem close (w : Tracks P S L T D K r) {q : U →L[ℝ] V} {s : V →L[ℝ] U} (y : V) :
    coordinate (q.comp P) (D (insert (S.comp s) y)) = q (P (T (S (s y)))) :=
  congrArg q (congrArg P (w.pure_read _))

end Tracks

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
