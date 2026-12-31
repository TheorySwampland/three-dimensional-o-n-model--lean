module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Laws

/-! Fix the tilt above the pivot, and use the base law for every
later probe. The choice of reference is respected both in the
initial sweep and in a renewal from any earlier generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Raw.Exchange (Correct Access Within Free beyond)
open March (Zone Spacing Next)
open Shield.Tree (Balls)

namespace Spot

variable (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)

open MeasureTheory NonGaussian
open Raw.Exchange (splice Carries)
open Frontier (Ordered)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}
variable {σ b q}

def reweight (D : Frontier.Layout T) (μ ν : Weight L.region (L.State B U)) (i : T) :=
  if D.level i < D.pivot then μ else ν

omit [Fintype B] [Fintype U] [Nonempty B] [Nonempty U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem reference (i : T) :
    (reweight D μ ν i).law = Frontier.reference D μ.law ν.law i := by
  unfold reweight Frontier.reference
  split <;> rfl

structure Priced (q : T → Spot L s.length) (D : Frontier.Layout T)
    (d : Bias (board σ b))
    (ξ : ProbabilityMeasure (SpinConfiguration 2))
    (K : Ordered L.Index (L.letter B U) (Pattern 2 L.region))
    (μ ν : Weight L.region (L.State B U)) : Prop where
  tilted : Carries μ ξ K d.weight
  base : Carries ν ξ K (fun _ => 1)
  scalar : ∀ x y, d.external x = d.external y
  lower : ∀ i, D.pivot ≤ D.level i → Disjoint d.terms (q i).tree

namespace Priced

variable (h : Priced q D d ξ K μ ν)


include h in
def initial (i : T) : Local σ b (q i) ξ K μ (reweight D μ ν i) := by
  unfold reweight
  split
  · exact pair h.tilted _ fun _ _ => h.scalar _ _
  exact single h.tilted h.base _ (fun _ _ => h.scalar _ _) (h.lower i (le_of_not_gt ‹_›))

include h in
omit [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem plain : Carries ν ξ K (Bias.plain (board σ b)).weight :=
  fun x => by rw [Bias.plain_weight]; exact h.base x

include h in
def later {i j : T} (hij : D.level i < D.level j) :
    Local σ b (q j) ξ K (reweight D μ ν i) (reweight D μ ν j) := by
  by_cases hi : D.level i < D.pivot
  · rw [show reweight D μ ν i = μ from ite_eq_left hi]
    exact h.initial _
  have hj := not_lt.mpr ((le_of_not_gt hi).trans hij.le)
  rw [show reweight D μ ν i = ν from ite_eq_right hi,
    show reweight D μ ν j = ν from ite_eq_right hj]
  exact pair h.plain _ fun _ _ => rfl

include h in
omit [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem bias (i : T) : ∃ a : Bias (board σ b),
    Carries (reweight D μ ν i) ξ K a.weight ∧ ∀ x y, a.external x = a.external y := by
  unfold reweight
  split
  · exact ⟨d,h.tilted,h.scalar⟩
  exact ⟨_,h.plain,fun _ _ => rfl⟩

end Priced

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
