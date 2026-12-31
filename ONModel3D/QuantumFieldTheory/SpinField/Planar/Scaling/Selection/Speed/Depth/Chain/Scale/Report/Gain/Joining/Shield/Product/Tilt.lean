module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Reserve

/-! For a positive finite tilt, the expectation of an observation of
the private table can be computed by first integrating at fixed spins.
The normalizing factor is the same for every retained observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

namespace Letter

variable {I B X : Type} {A : I → Type}
    [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [MeasurableSpace B] [Fintype X] {K : Ordered I A B}
    {J : Ordered I A X} {S P : Finset I}
    {r : (∀ i, A i) → X} {μ : Measure (B × (∀ i, A i))}
    {p : Law X} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {π : SpinConfiguration 2 → B} {w : B × (∀ i, A i) → ℝ} {C : ℝ}

private theorem weight_mean (h : Sample ν π K μ) (hw : Measurable w)
    (hc : 0 < C) (hu : ∀ x, 0 < w x ∧ w x ≤ C)
    (f : (∀ i, A i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∫ x, w x * f x.2 ∂μ) = ∫ σ,
      (K.law (π σ)).mean (fun x => w (π σ,x) * f x) ∂ν.toMeasure := by
  let g := fun x : B × (∀ i, A i) => w x * f x.2 / C
  have hg : Bounded g := by
    refine ⟨(hw.mul ((measurable_of_countable f).comp measurable_snd)).div_const C,
      fun x => div_nonneg (mul_nonneg (hu x).1.le (hf _).1) hc.le,?_⟩
    intro x
    exact (div_le_one hc).mpr ((mul_le_of_le_one_right (hu x).1.le (hf _).2).trans (hu x).2)
  have he (x) : C * g x = w x * f x.2 := mul_div_cancel₀ _ hc.ne'
  have hh := congrArg (C * ·) (h.mean _ hg)
  simp only [← integral_const_mul,← Law.mean_const_mul,he] at hh
  exact hh

def tilted_stage (h : Sample ν π K μ) (hw : Measurable w)
    (hc : 0 < C) (hu : ∀ x, 0 < w x ∧ w x ≤ C)
    (ha : K.Feeds J P S r) (ho : ∀ b, Ordered.Uses P (fun x => w (b,x)))
    (hp : ∀ f : X → ℝ,
      (∫ x, f (r x.2) ∂μ.tilted (fun x => Real.log (w x))) = p.mean f) :
    Stage K J P S r (μ.tilted (fun x => Real.log (w x))) p where
  base := ν.toMeasure
  state := π
  scale := ∫ x, w x ∂μ
  weight b x := w (b,x)
  feeds := ha
  outside := ho
  law := hp
  record f hf := by
    rw [integral_tilted]
    simp only [Real.exp_log (hu _).1,smul_eq_mul,div_mul_eq_mul_div,integral_div]
    rw [weight_mean h hw hc hu f hf]

def reference_stage (h : Sample ν π K μ) (ha : K.Feeds J P S r)
    (hp : ∀ f : X → ℝ, (∫ x, f (r x.2) ∂μ) = p.mean f) :
    Stage K J P S r μ p where
  base := ν.toMeasure
  state := π
  scale := 1
  weight _ _ := 1
  feeds := ha
  outside := fun _ _ _ _ => rfl
  law := hp
  record f hf := by
    simp only [one_mul,div_one]
    exact h.mean _ ⟨(measurable_of_countable f).comp measurable_snd,
      fun x => (hf x.2).1,fun x => (hf x.2).2⟩

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
