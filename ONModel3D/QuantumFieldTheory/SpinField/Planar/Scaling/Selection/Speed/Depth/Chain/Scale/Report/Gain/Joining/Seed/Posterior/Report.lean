module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Pull
import Mathlib.Tactic.Linarith

/-! Apply a paid comparison to the finite report, then transport
its bound to every reading of the actual energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open Shield.Frontier (Reads Display slice cell)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical ENNReal ProbabilityTheory
open StatisticalMechanics
open Shield.Raw (Weight Evidence)

variable {Ω X W Y U : Type} {Λ : Finset Site} [MeasurableSpace Ω] [Fintype X] [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W] {w : Weight Λ W}
    {a : Pattern 2 Λ × W → U} {F : Pattern 2 Λ × W → ℝ} {E : ℝ}
    {r : W → X} {b : X → Y} {p : X → ℝ}

theorem barrier [IsProbabilityMeasure w.law] (h : Display w.law (r ∘ Prod.snd) p)
    (hp : Priced w (.record (id ∘ r)) (.record (b ∘ r)) a E) (ha : Reads a F) :
    Barrier w.law (r ∘ Prod.snd) p b F E := by
  intro g hg M hM ht
  obtain ⟨Z,⟨_,hz⟩,hm,hc⟩ := hp
  let D (x : X) := |(∫ z, g z ∂slice w.law (r ∘ Prod.snd) id x) -
    ∫ z, g z ∂slice w.law (r ∘ Prod.snd) b (b x)|
  have hi (z : Pattern 2 Λ × W) : D (r z.2) ≤ M * Z z := by
    have hd := compare_abs (hc z) hM ht (fun x y h => hg x y (ha x y h))
    rw [w.slice r id,w.slice r b,id_eq] at hd
    exact hd.trans (by linarith)
  refine (h.law D).symm.trans_le ?_
  have h₁ : (∫ z, D (r z.2) ∂w.law) ≤ M * E := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((hz.integrable w.law).const_mul M) (.of_forall hi)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hM.le
  have h₂ : 0 ≤ ∫ z, D (r z.2) ∂w.law := integral_nonneg fun _ => abs_nonneg _
  simp only [Function.comp_apply]
  linarith only [h₁,h₂]

variable {μ : Measure Ω} [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    {s : Ω → Pattern 2 Λ × W} {f : Ω → ℝ}

theorem report (hs : Measurable s) (hw : μ.map s = w.law)
    (h : Display μ ((r ∘ Prod.snd) ∘ s) p) (hf : Measurable f) (hF : Measurable F)
    (he : f =ᵐ[μ] F ∘ s) (ha : Reads a F)
    (hp : Priced w (.record (id ∘ r)) (.record (b ∘ r)) a E) :
    Barrier μ ((r ∘ Prod.snd) ∘ s) p b f E := by
  have : IsProbabilityMeasure w.law := hw ▸ inferInstanceAs (IsProbabilityMeasure (μ.map s))
  have hd := pull_display hs hw h (fun t => measurable_snd
    (Set.toFinite (r ⁻¹' t)).measurableSet)
  exact pull hs hw hd hf hF he (barrier hd hp ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
