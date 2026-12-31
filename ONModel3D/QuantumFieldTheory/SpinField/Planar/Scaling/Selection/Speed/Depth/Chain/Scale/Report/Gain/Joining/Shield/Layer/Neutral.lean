module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Unused

/-! Replace every unused private row while keeping the same
normalizing constant in the microscopic price. Only the retained
inputs and the pinned raw spins can affect a posterior test. -/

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

variable {B : Board Λ A} {d : Bias B}

structure Neutral (P : Finset I) (w : Weight Λ (∀ i, A i)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (K : Ordered I A (Pattern 2 Λ)) (d : Bias B) where
  closed : K.Closed P
  rows : ∀ i u, Measurable fun η => (K.kernel i η u).mass (u i)
  priced : d.terms ⊆ P
  carries : Carries w ν K d.weight
  factor : Draw Λ (∀ i, A i) → ℝ
  supports : Local P factor
  measurable : Measurable factor
  positive : ∀ x, 0 < factor x
  bound : ∃ C, ∀ x, factor x ≤ C
  value : ∀ x, d.weight x = ENNReal.ofReal (factor x)

namespace Neutral

variable (a : Neutral P w ν K d)

def origin (x : Draw Λ (∀ i, A i)) :=
  Raw.original ν (Raw.measurable_law (Delete.measurable (P := P) (x := x) a.rows))

def weight (x : Draw Λ (∀ i, A i)) : Weight Λ (∀ i, A i) where
  value y := (a.origin x).value y * ENNReal.ofReal (a.factor y)
  measurable := (a.origin x).measurable.mul a.measurable.ennreal_ofReal
  positive y := ENNReal.mul_pos ((a.origin x).positive _).ne'
    (ENNReal.ofReal_pos.mpr (a.positive _)).ne'
  upper := by
    obtain ⟨C,hC,hc⟩ := (a.origin x).upper
    obtain ⟨D,hD⟩ := a.bound
    exact ⟨C*ENNReal.ofReal D,ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
      fun y => mul_le_mul (hc y) (ENNReal.ofReal_le_ofReal (hD y)) bot_le bot_le⟩

theorem frozen_carries (x : Draw Λ (∀ i, A i)) :
    Carries (a.weight x) ν (frozen K P x) (bias d a.priced).weight := by
  intro y
  exact congrArg (ENNReal.ofReal (density ν (frozen K P x).law y) * ·) (a.value y).symm

theorem same (hd : Knows P D) (hf : Bounded f) (he : Local P f) (x y : Draw Λ (∀ i, A i)) :
    (∫ z, f z ∂w.posterior D y) = ∫ z, f z ∂(a.weight x).posterior D y := by
  have hw : Carries w ν K (fun z => ENNReal.ofReal (a.factor z)) := by
    intro z
    exact (a.carries z).trans (congrArg (_ * ·) (a.value z))
  have hv : Carries (a.weight x) ν (frozen K P x) (fun z => ENNReal.ofReal (a.factor z)) :=
    fun _ => rfl
  exact (change a.closed).posterior hw hv (fun _ => (a.positive _).le)
    a.supports hd hf he y

end Neutral

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
