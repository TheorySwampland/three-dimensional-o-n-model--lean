module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Post
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Finite

/-! A stopped vector of letters carries the same private transformation
in both measures. The only input to the power comparison then concerns
these stopped letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

namespace Letter

variable {I B B' X Y : Type} {A : I → Type}
    [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [MeasurableSpace B] [MeasurableSpace B']
    [Fintype X] [MeasurableSpace Y] {K : Ordered I A B} {K' : Ordered I A B'}
    {J : Ordered I A X} {S P P' : Finset I}
    {r : (∀ i, A i) → X}
    {μ : Measure (B × (∀ i, A i))} {ν : Measure (B' × (∀ i, A i))}
    {p q : Law X}

structure Stage (K : Ordered I A B) (J : Ordered I A X) (P S : Finset I)
    (r : (∀ i, A i) → X) (μ : Measure (B × (∀ i, A i))) (p : Law X) where
  base : Measure (SpinConfiguration 2)
  state : SpinConfiguration 2 → B
  scale : ℝ
  weight : B → (∀ i, A i) → ℝ
  feeds : K.Feeds J P S r
  outside : ∀ b, Ordered.Uses P (weight b)
  record : ∀ f : (∀ i, A i) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
    (∫ w, f w.2 ∂μ) = (∫ b, (K.law (state b)).mean
      (fun x => weight (state b) x * f x) ∂base) / scale
  law : ∀ f : X → ℝ, (∫ w, f (r w.2) ∂μ) = p.mean f

theorem Stage.output (h : Stage K J P S r μ p)
    (f : X → (∀ i, A i) → ℝ) (hf : ∀ x, Ordered.Uses S (f x))
    (hb : ∀ x w, f x w ∈ Set.Icc 0 1) :
    (∫ w, f (r w.2) w.2 ∂μ) = p.mean (fun x => (J.law x).mean (f x)) := by
  rw [← h.law, h.record (fun w => f (r w) w) (fun _ => hb _ _),
    h.record (fun w => (J.law (r w)).mean (f (r w))) (fun w =>
      ⟨Law.mean_nonneg _ (fun _ => (hb _ _).1),Law.mean_le _ (fun _ => (hb _ _).2)⟩)]
  exact congrArg (· / h.scale) (integral_congr_ae (.of_forall fun b =>
    h.feeds.post (h.state b) (h.outside _) f hf))

theorem Stage.process (h : Stage K J P S r μ p) (h' : Stage K' J P' S r ν q)
    (f : X → (∀ i, A i) → Y)
    (hf : ∀ x w z, (∀ i ∈ S, w i = z i) → f x w = f x z) :
    Process p q μ ν (fun w => f (r w.2) w.2) (fun w => f (r w.2) w.2) := by
  intro g hg
  let t (x : X) (w : ∀ i, A i) := g (f x w)
  have ht (x : X) : Ordered.Uses S (t x) :=
    fun w z he => congrArg g (hf x w z he)
  have hb (x : X) (w : ∀ i, A i) : t x w ∈ Set.Icc 0 1 := ⟨hg.lower _,hg.upper _⟩
  exact ⟨fun x => (J.law x).mean (t x),fun x =>
    ⟨(J.law x).mean_nonneg (fun w => (hb x w).1),
      (J.law x).mean_le (fun w => (hb x w).2)⟩,h.output t ht hb,h'.output t ht hb⟩

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
