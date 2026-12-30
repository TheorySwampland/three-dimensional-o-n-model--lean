module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Heat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two positive null heat factors and their opposite motions.
Only commutation across the two different factors is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable {A B : ℝ → H →L[ℂ] H}

theorem Rate.conjugate (h : Rate A x y) (J : Conjugation H) :
    Rate (dual J A) (J.act x) (J.act y) := by
  unfold Rate at *
  refine ((J.act.continuous.tendsto y).comp h).congr fun t => ?_
  rw [Function.comp_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, map_sub,
    dual, J.push_apply, J.twice, Complex.coe_smul]

theorem Branch.conjugate (h : Branch A) (J : Conjugation H) : Branch (dual J A) where
  contract t ht x := by
    rw [dual, J.push_apply, J.act.norm_map]
    exact (h.contract t ht _).trans_eq (J.act.norm_map _)
  strong x := by
    simpa only [Function.comp_def, dual, J.push_apply, J.twice] using
      (J.act.continuous.tendsto _).comp (h.strong (J.act x))
  add s hs t ht x := by
    simp only [dual, J.push_apply, J.twice, h.add _ hs _ ht]
  symmetric t ht x y := by
    rw [dual, J.push_apply, J.push_apply]
    conv_lhs => rw [← J.twice x, J.inner_eq]
    conv_rhs => rw [← J.twice y, J.inner_eq]
    exact (h.symmetric t ht _ _).symm
  smooth t ht x := by
    obtain ⟨y,hy⟩ := h.smooth t ht (J.act x)
    exact ⟨_,hy.conjugate J⟩

theorem Split.conjugate (h : Split p A B) (J : Conjugation H) :
    Split (dual J p) (dual J A) (dual J B) where
  first := h.first.conjugate J
  second := h.second.conjugate J
  commute s hs t ht x := by
    simp only [dual, J.push_apply, J.twice, h.commute _ hs _ ht]
  split t ht x := by
    simp only [dual, J.push_apply, J.twice, h.split _ ht]

def ScaledBy (l : Flow (Motion H)) (A : ℝ → H →L[ℂ] H) : Prop :=
  ∀ r : ℝ, ∀ t > 0, ∀ x, l r (A t x) = A (exp r*t) (l r x)

theorem ScaledBy.up (h : ScaledBy l A) (ht : 0 < t) (hs : 0 < s) (x : H) :
    stretch l t (A s x) = A ((1+t)*s) (stretch l t x) := by
  change l (log (1+t)) (A s x) = _
  rw [h _ _ hs, Real.exp_log (by positivity)]
  rfl

theorem ScaledBy.down (h : ScaledBy l A) (hh : Heats J l p)
    (ht : 0 < t) (hs : 0 < s) (x : H) :
    stretch l t (dual J A s x) = dual J A ((1/(1+t))*s) (stretch l t x) := by
  have hj (u : ℝ) (y : H) : J.act (l u y) = l (-u) (J.act y) := by
    rw [← hh.flip, J.twice]
  have hl (u : ℝ) (y : H) : l u (J.act y) = J.act (l (-u) y) := by rw [hj, neg_neg]
  change l (log (1+t)) (J.push (A s) x) =
    J.push (A ((1/(1+t))*s)) (l (log (1+t)) x)
  rw [J.push_apply, J.push_apply, hl, hj _ x, h _ _ hs, Real.exp_neg,
    Real.exp_log (by positivity), one_div]

variable [CompleteSpace H]

structure Direction (J : Conjugation H) (l : Flow (Motion H))
    (p A B : ℝ → H →L[ℂ] H) : Prop where
  heats : Heats J l p
  levels : Levels (unitRadial J l p)
  factor : Split p A B
  up : ScaledBy l A
  down : ScaledBy l B
  forward : ∀ s > 0, ∀ t > 0, ∀ x, A s (dual J B t x) = dual J B t (A s x)
  backward : ∀ s > 0, ∀ t > 0, ∀ x, B s (dual J A t x) = dual J A t (B s x)

theorem Direction.swap (h : Direction J l p A B) : Direction J l p B A :=
  ⟨h.heats,h.levels,h.factor.swap,h.down,h.up,h.backward,h.forward⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
