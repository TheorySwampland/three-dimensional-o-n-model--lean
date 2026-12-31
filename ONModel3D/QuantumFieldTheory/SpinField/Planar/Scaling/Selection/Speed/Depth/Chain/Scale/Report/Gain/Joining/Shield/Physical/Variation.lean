module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Probe
import Mathlib.Tactic.Ring

/-! Convert the one-sided comparison into total variation on a
possibly non-surjective display. This controls the first report
cost even when many records in the ambient product are impossible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open Raw (Weight Probe Evidence Tilt)

namespace Physical

variable {Λ : Finset Site} {W X : Type}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {w v : Weight Λ W} [IsProbabilityMeasure w.law] [IsProbabilityMeasure v.law]
    {r : W → X} {a b χ : ℝ} {t : Tilt (Pattern 2 Λ × W) a b}

theorem display (w : Weight Λ W) [IsProbabilityMeasure w.law] (r : W → X) :
    Display w.law (r ∘ Prod.snd) (atom w r) :=
  ⟨fun s => measurable_snd (Set.toFinite (r ⁻¹' s)).measurableSet,evaluate w r⟩

theorem variation (h : Comparison w t v.law (r ∘ Prod.snd) (r ∘ Prod.snd) χ)
    (hx : 0 ≤ χ) :
    ∑ x, |atom (t.weight w) r x - atom v r x| ≤ 2*h.error := by
  have : IsProbabilityMeasure (t.weight w).law := t.probability w
  let p := atom (t.weight w) r
  let q := atom v r
  let g : X → ℝ := fun x => if p x ≤ q x then 1 else 0
  have hg : Bounded g :=
    ⟨measurable_of_finite _,fun _ => by unfold g; split <;> norm_num,
      fun _ => by unfold g; split <;> norm_num⟩
  have hm : Measurable (r ∘ (Prod.snd : Pattern 2 Λ × W → W)) :=
    (measurable_of_finite _).comp measurable_snd
  have ht := h.close hx hm g hg
  rw [(display v r).law,(display (t.weight w) r).law] at ht
  have hp : ∑ x, p x = 1 := by simpa [p] using (evaluate (t.weight w) r (fun _ => 1)).symm
  have hq : ∑ x, q x = 1 := by simpa [q] using (evaluate v r (fun _ => 1)).symm
  have he (x : X) : |p x - q x| = 2*(q x*g x - p x*g x) + (p x - q x) := by
    unfold g
    split
    · rename_i h
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp h).le)]
    ring
  change ∑ x, |p x - q x| ≤ _
  simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,hp,hq,sub_self,add_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ht) (by norm_num)

variable {Y Z A : Type} [Fintype Y] [Fintype Z] [Fintype A]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass A]
    {P : Probe Λ W} {H : W → Y} {E : W → Z} {U : W → A} {δ : ℝ}

theorem probe (h : Comparison w t v.law
    ((fun x => ((H x,E x),U x)) ∘ Prod.snd) ((fun x => ((H x,E x),U x)) ∘ Prod.snd) χ)
    (hx : 0 ≤ χ) (hp : P.ref = t.weight w)
    (hk : P.known = Evidence.record H) (he : P.extra = Evidence.record E)
    (hu : ∀ x y : Pattern 2 Λ × W, U x.2 = U y.2 → P.read.view x = P.read.view y)
    (ht : Trace.cost univ (atom v (fun x => ((H x,E x),U x))) Prod.fst Prod.snd Prod.fst ≤ δ) :
    2 * (∫ x, P.first x ∂P.ref.law) ≤ δ + 4*(2*h.error) := by
  have : IsProbabilityMeasure P.ref.law := hp.symm ▸ t.probability w
  refine first_of_base (display _ _) hk he hu (display _ _).nonneg ht ?_
  rw [hp]
  exact variation h hx

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
