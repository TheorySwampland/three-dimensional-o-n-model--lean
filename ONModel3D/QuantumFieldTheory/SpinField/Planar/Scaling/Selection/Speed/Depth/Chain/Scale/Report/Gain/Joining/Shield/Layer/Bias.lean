module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Board

/-! A tilt is a product of local factors plus an external factor.
Interior terms are exchanged between two tilted samples. In a
comparison against the reference all tilted sites may instead be
left outside the exchanged region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

variable {B : Board Λ A}

structure Bias (B : Board Λ A) where
  terms : Finset I
  external : Draw Λ (∀ i, A i) → ℝ≥0∞
  factor : I → Draw Λ (∀ i, A i) → ℝ≥0∞
  local_eq : ∀ i ∈ terms, ∀ x y, B.Inputs i x y → factor i x = factor i y

namespace Bias

variable (b : Bias B)

def weight (x : Draw Λ (∀ i, A i)) := b.external x * ∏ i ∈ b.terms, b.factor i x

theorem pair (h : B.Cross S R x y)
    (hx : b.external (splice S R x y) = b.external x)
    (hy : b.external (splice S R y x) = b.external y) :
    b.weight (splice S R x y) * b.weight (splice S R y x) = b.weight x * b.weight y := by
  unfold weight
  rw [hx,hy,mul_mul_mul_comm,mul_mul_mul_comm (b.external x) _ (b.external y),
    ← prod_mul_distrib,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  by_cases ht : i ∈ R
  · rw [← b.local_eq i hi _ _ (h.new ht).toInputs,
      ← b.local_eq i hi _ _ (h.symm.new ht).toInputs,mul_comm]
  rw [← b.local_eq i hi _ _ (h.old ht).toInputs,← b.local_eq i hi _ _ (h.symm.old ht).toInputs]

theorem single (h : B.Cross S R x y)
    (hx : b.external (splice S R x y) = b.external x)
    (ht : Disjoint b.terms R) : b.weight (splice S R x y) = b.weight x := by
  unfold weight
  rw [hx]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  exact (b.local_eq i hi _ _ (h.old (disjoint_left.mp ht hi)).toInputs).symm

end Bias

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
