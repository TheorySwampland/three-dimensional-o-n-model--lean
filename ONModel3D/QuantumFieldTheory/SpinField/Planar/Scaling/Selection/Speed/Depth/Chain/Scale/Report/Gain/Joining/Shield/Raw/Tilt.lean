module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Sample
import Mathlib.Tactic.Positivity

/-! Normalize the positive microscopic tilt only once. Conditioned
laws at every later level use this same joint density. The depth
choice depends on the two bounds for the original tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

open NonGaussian
open UniqueCFT.Report (Law)

variable {K : Pattern 2 Λ → Law W}

def original (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hk : ∀ i, Measurable (fun η => (K η).mass i)) : Weight Λ W where
  value x := ENNReal.ofReal (density ν K x)
  measurable := (measurable_density hk).ennreal_ofReal
  positive _ := ENNReal.ofReal_pos.mpr (density_pos _)
  upper := by
    let u := windowDensity 2 Λ (betaChi,ν)
    refine ⟨ENNReal.ofReal ‖u‖,ENNReal.ofReal_ne_top,fun x => ENNReal.ofReal_le_ofReal ?_⟩
    exact (mul_le_of_le_one_right (windowDensity_nonneg ..) ((K x.1).le_one x.2)).trans
      ((le_abs_self _).trans (u.norm_coe_le_norm x.1))

structure Tilt (Ω : Type) [MeasurableSpace Ω] (l r : ℝ) where
  factor : Ω → ℝ
  measurable : Measurable factor
  lower : 0 < l
  upper : 0 < r
  bounds : ∀ x, factor x ∈ Set.Icc l r

namespace Tilt

variable {l r : ℝ} (t : Tilt (Pattern 2 Λ × W) l r) (w : Weight Λ W)

omit [Fintype W] [MeasurableSingletonClass W] in
theorem positive (x) : 0 < t.factor x := t.lower.trans_le (t.bounds x).1

variable [IsProbabilityMeasure w.law]

omit [Fintype W] [MeasurableSingletonClass W] in
theorem integrable : Integrable t.factor w.law :=
  (integrable_const r).mono' t.measurable.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (t.positive x).le]
    exact (t.bounds x).2)

omit [Fintype W] [MeasurableSingletonClass W] in
theorem mean_pos : 0 < ∫ x, t.factor x ∂w.law := by
  refine t.lower.trans_le ?_
  simpa using integral_mono (μ := w.law) (integrable_const l) (t.integrable w)
    (fun x => (t.bounds x).1)

def weight : Weight Λ W where
  value x := w.value x * ENNReal.ofReal (t.factor x / ∫ z, t.factor z ∂w.law)
  measurable := w.measurable.mul (t.measurable.div_const _).ennreal_ofReal
  positive x := ENNReal.mul_pos (w.positive x).ne'
    (ENNReal.ofReal_pos.mpr (div_pos (t.positive x) (t.mean_pos w))).ne'
  upper := by
    obtain ⟨c,hc,h⟩ := w.upper
    exact ⟨c*ENNReal.ofReal (r / ∫ z, t.factor z ∂w.law),
      ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top,fun x =>
        mul_le_mul (h x) (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (t.bounds x).2 (t.mean_pos w).le)) bot_le bot_le⟩

omit [Fintype W] [MeasurableSingletonClass W] in
theorem law : (t.weight w).law = w.law.tilted fun x => Real.log (t.factor x) := by
  unfold Weight.law weight Measure.tilted
  simp only [Real.exp_log (t.positive _)]
  exact withDensity_mul _ w.measurable (t.measurable.div_const _).ennreal_ofReal

omit [Fintype W] [MeasurableSingletonClass W] in
theorem probability : IsProbabilityMeasure (t.weight w).law := by
  rw [t.law w]
  apply isProbabilityMeasure_tilted
  simp only [Real.exp_log (t.positive _)]
  exact t.integrable w

omit [Fintype W] [MeasurableSingletonClass W] in
theorem reserve {T : Type} {L : Frontier.Layout T} {q : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (V : ℕ) (hf : ∀ I : Finset T, (I.filter fun i => L.level i < L.pivot).card ≤ V)
    (hd : ∀ k : ℕ, L.last < L.pivot + 2*L.width*k → r/l*q^(4*(k-V)) ≤ q^(2*k)) :
    Frontier.Reserve L (t.weight w).law w.law q (r/l) V := by
  rw [t.law]
  exact ⟨hq,hu,(div_pos t.upper t.lower).le,
    Frontier.tilt_compare t.lower t.upper t.measurable t.bounds,hf,hd⟩

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
