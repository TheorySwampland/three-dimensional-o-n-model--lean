module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Tables
import Mathlib.Tactic.NormNum

/-! A large batch below the tilt is already covered by the absolute
price ratio of the finite volume. Its estimate is independent of how
many additional layers of unpriced sensors have been inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Cut

variable {η : Pattern 2 L.region} {T : Type} {I : Finset T} {F : Slice L I}


private theorem ceiling {Λ : Finset Site} {W : Type} [MeasurableSpace W]
    {l u : ℝ} (w : Raw.Weight Λ W) [IsProbabilityMeasure w.law]
    (s t : Raw.Tilt (Pattern 2 Λ × W) l u) {f : Pattern 2 Λ × W → ℝ} (hf : Bounded f) :
    ratio w s t * (∫ x, f x ∂(s.weight w).law) ≤ (u/l) * ∫ x, f x ∂w.law := by
  have hm : l ≤ ∫ x, t.factor x ∂w.law := by
    simpa using integral_mono (μ := w.law) (integrable_const l) (t.integrable w)
      (fun x => (t.bounds x).1)
  rw [ratio,s.law,integral_tilted]
  simp only [Real.exp_log (s.positive _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rw [mul_div_cancel₀ _ (s.mean_pos w).ne',← integral_const_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (integral_nonneg fun x => mul_nonneg s.upper.le (hf.lower x)) s.lower hm)
  refine div_le_div_of_nonneg_right ?_ (t.mean_pos w).le
  exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (s.positive x).le (hf.lower x))
    ((hf.integrable _).const_mul _) (.of_forall fun x =>
      mul_le_mul_of_nonneg_right (s.bounds x).2 (hf.lower x))

theorem large (hu : Unpriced ρ r k) (ha : A ⊆ earlier L k)
    (hp : (3:ℝ)^Z.card ≤ δ) (hχ : χ ≤ 1) :
    estimate hν t r (restore r ∅ ρ.kernel) p k D A δ χ := by
  intro f hf
  rw [← hu.mean ha hν t p f hf]
  let w := (r.restart t p k hν).base
  let q := law t A w
  let q' := law t A (r.restart t (retain p D) k hν).weight
  let a := ratio w ((retain p D).tilt L b k) (p.tilt L b k)
  change |a*q'.mean f - q.mean f| ≤ δ*(q.mean f)^χ
  have hq := q.mean_nonneg (fun i => (hf i).1)
  have hy : q.mean f ≤ (q.mean f)^χ := by
    rcases hq.eq_or_lt with he|he
    · exact he.symm.le.trans (Real.rpow_nonneg hq _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge he (q.mean_le (fun i => (hf i).2)) hχ
  have hδ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := Z.card)).trans hp
  have ht : a*q'.mean f ≤ (3:ℝ)^Z.card*q.mean f := by
    let g := fun x : Pattern 2 L.region × L.State B U => f (stopped A b x.2)
    have hg : Bounded g :=
      ⟨(measurable_of_finite (f ∘ stopped A b)).comp measurable_snd,
        fun _ => (hf _).1,fun _ => (hf _).2⟩
    have hs := ceiling w ((retain p D).tilt L b k) (p.tilt L b k) hg
    rw [← div_pow,show (3/2:ℝ)/(1/2) = 3 by norm_num] at hs
    rw [show q'.mean f = _ from (law_mean t A (r.restart t (retain p D) k hν).weight f).symm,
      show q.mean f = _ from (law_mean t A w f).symm]
    exact hs
  have ha' : 0 ≤ a*q'.mean f := mul_nonneg ratio_pos.le (q'.mean_nonneg fun i => (hf i).1)
  refine abs_sub_le_iff.mpr ⟨(sub_le_self _ hq).trans (ht.trans ?_),
    (sub_le_self _ ha').trans (hy.trans (le_mul_of_one_le_left (hq.trans hy) hδ))⟩
  exact mul_le_mul hp hy hq (zero_le_one.trans hδ)

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
