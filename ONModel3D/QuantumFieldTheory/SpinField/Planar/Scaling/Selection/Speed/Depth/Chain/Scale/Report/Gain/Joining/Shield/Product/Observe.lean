module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Freeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Tilt

/-! Read a fixed vector of reports on both histories. Conditional on
the stopped letters, a single frozen history suffices for all rows
read after the stops. This also handles a retained exterior weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open StatisticalMechanics
open Raw (Tilt Weight)
open UniqueCFT.Report (Law)

namespace Ordered

variable {I X Y : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [Fintype X] [MeasurableSpace Y] {Λ : Finset Site}
    {K K' : Ordered I A (Pattern 2 Λ)} {P Q S : Finset I}
    {r : (∀ i, A i) → X} {f : (∀ i, A i) → Y}
    {p q : Law X} {a b : ℝ}
    {s : Tilt (Pattern 2 Λ × (∀ i, A i)) a b}
    {w : Weight Λ (∀ i, A i)} [IsProbabilityMeasure w.law]
    {μ : Measure (Pattern 2 Λ × (∀ i, A i))}
    {σ τ : ProbabilityMeasure (SpinConfiguration 2)}
    {π : SpinConfiguration 2 → Pattern 2 Λ}

theorem Fence.observe (h : K.Fence P S r) (h' : K'.Fence Q S r)
    (hk : Sample σ π K w.law) (hk' : Sample τ π K' μ)
    (hr : Function.Surjective r)
    (ho : K.level = K'.level)
    (hc : ∀ i ∈ S, ∀ c b w, K'.kernel i c w = K.kernel i b w)
    (hw : ∀ b, Uses P (fun x => s.factor (b,x)))
    (hp : ∀ g : X → ℝ, (∫ x, g (r x.2) ∂(s.weight w).law) = p.mean g)
    (hq : ∀ g : X → ℝ, (∫ x, g (r x.2) ∂μ) = q.mean g)
    (hf : ∀ w z, r w = r z → (∀ i ∈ S, w i = z i) → f w = f z) :
    Letter.Process p q (s.weight w).law μ (f ∘ Prod.snd) (f ∘ Prod.snd) := by
  obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure (StatisticalMechanics.reference 2 Λ)
  let g (x : X) (w : ∀ i, A i) := f (patch S w (Function.surjInv hr x))
  have h₁ : ∀ x w z, (∀ i ∈ S, w i = z i) → g x w = g x z := by
    intro x w z he
    apply congrArg f
    funext j
    by_cases hj : j ∈ S
    · simp only [patch,ite_eq_left hj,he j hj]
    simp only [patch,ite_eq_right hj]
  have h₂ : (fun x : Pattern 2 Λ × (∀ i, A i) => g (r x.2) x.2) = f ∘ Prod.snd := by
    funext x
    exact hf _ _ (h.fixed hr _ _) (fun i hi => ite_eq_left hi)
  simp only [s.law w] at hp ⊢
  have ht := Letter.tilted_stage hk s.measurable s.upper
    (fun x => ⟨s.positive x,(s.bounds x).2⟩) (h.feeds b hr) hw hp
  have hu := Letter.reference_stage hk' (h.second b hr h' ho (fun i hi c => hc i hi c b)) hq
  simpa only [h₂] using ht.process hu g h₁

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
