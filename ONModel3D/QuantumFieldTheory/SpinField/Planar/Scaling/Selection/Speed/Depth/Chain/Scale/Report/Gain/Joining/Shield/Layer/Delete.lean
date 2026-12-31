module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Overlay
import Mathlib.Tactic.Ring

/-! A change of rows above a closed set preserves every weighted
posterior numerator on that set, even for specified zero-probability
values of the pinned angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Raw (Evidence Weight Draw pin density)
open Raw.Exchange (Carries)
open Frontier (Bounded Ordered)
open UniqueCFT.Report (Law)
open scoped ENNReal Classical

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K J : Ordered I A (Pattern 2 Λ)}
    {w v : Weight Λ (∀ i, A i)} {D : Evidence (∀ i, A i)}
    {x : Draw Λ (∀ i, A i)} {P : Finset I}
    {p f : Draw Λ (∀ i, A i) → ℝ}

namespace Delete

structure Change (K J : Ordered I A (Pattern 2 Λ)) (P : Finset I) : Prop where
  level : K.level = J.level
  left : K.Closed P
  right : J.Closed P
  same : ∀ σ, ∀ i ∈ P, K.kernel i σ = J.kernel i σ

def Local (P : Finset I) (f : Draw Λ (∀ i, A i) → ℝ) :=
  ∀ η, Ordered.Uses P fun u => f (η,u)

def Knows (P : Finset I) (D : Evidence (∀ i, A i)) :=
  ∀ u v, (∀ i ∈ P, u i = v i) → D.code u v

def charge {ν : ProbabilityMeasure (SpinConfiguration 2)} (D : Evidence (∀ i, A i)) (x : Draw Λ (∀ i, A i))
    (p f : Draw Λ (∀ i, A i) → ℝ) (η : Pattern 2 Λ) (u : ∀ i, A i) :=
  if D.code x.2 u then windowDensity 2 Λ (betaChi,ν) η * p (η,u)*f (η,u) else 0

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem local_charge (hd : Knows P D) (hp : Local P p) (hf : Local P f) (η : Pattern 2 Λ) :
    Ordered.Uses P (charge (ν := ν) D x p f η) := by
  intro u v he
  have hh : D.code x.2 u ↔ D.code x.2 v :=
    ⟨fun h => D.equiv.trans h (hd _ _ he),fun h => D.equiv.trans h (D.equiv.symm (hd _ _ he))⟩
  simp only [charge,hh,hp η _ _ he,hf η _ _ he]

omit [∀ i, MeasurableSingletonClass (A i)] in
theorem weighted (hw : Carries w ν K (fun z => ENNReal.ofReal (p z)))
    (hp : ∀ z, 0 ≤ p z) (hf : Bounded f) (η : Pattern 2 Λ) :
    (∑ u, w.piece D x (η,u) * ENNReal.ofReal (f (pin D.pins x (η,u)))) =
    let ξ := (pin D.pins x (η,x.2)).1
    ENNReal.ofReal ((K.law ξ).mean (charge (ν := ν) D x p f ξ)) := by
  let ξ := (pin D.pins x (η,x.2)).1
  have ha (u : ∀ i, A i) : 0 ≤ charge (ν := ν) D x p f ξ u := by
    unfold charge
    split
    · exact mul_nonneg (mul_nonneg (windowDensity_nonneg ..) (hp _)) (hf.lower _)
    exact le_rfl
  refine Eq.trans ?_ (ENNReal.ofReal_sum_of_nonneg
    (s := univ) (f := fun u => (K.law ξ).mass u * charge (ν := ν) D x p f ξ u)
    (fun u _ => mul_nonneg ((K.law ξ).positive _).le (ha u))).symm
  refine sum_congr rfl fun u _ => ?_
  change (if D.code x.2 u then w.value (ξ,u) else 0) * ENNReal.ofReal (f (ξ,u)) = _
  unfold charge
  split
  · rw [hw,← ENNReal.ofReal_mul (Raw.density_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Raw.density_pos _).le (hp _))]
    unfold density
    exact congrArg ENNReal.ofReal (by ring)
  simp

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
