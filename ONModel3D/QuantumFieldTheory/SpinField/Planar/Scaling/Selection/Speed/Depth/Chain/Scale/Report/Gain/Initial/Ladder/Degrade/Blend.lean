module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Private

/-! Compress a reconstructed Gaussian observation with fresh
heights and fresh Gaussian noise. A single private channel works for
every signal whose means transform correctly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open Recovery.Letter
open Recovery.Letter.Channel (Decoder)
open UniqueCFT.Report (Law)

structure Blend (E J D I : Type) [MeasurableSpace E] [Fintype J] [MeasurableSpace D]
    [Fintype I] where
  run : E × D → (J → ℝ) × (I → ℝ) → I → ℝ
  measurable : Measurable (Function.uncurry run)
  noise : ∀ v, MeasurePreserving (run v)
    ((Heat.noise J).prod (Heat.noise I)) (Heat.noise I)

namespace Blend

variable {E J D I A B : Type} [MeasurableSpace E] [Fintype J] [MeasurableSpace D]
    [Fintype I] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {π : Measure E} [IsProbabilityMeasure π] {ρ : Measure D} [IsProbabilityMeasure ρ]
    (M : Blend E J D I)
local notation "X" => (E × (J → ℝ))
local notation "Y" => (D × (I → ℝ))

def apply (z : X × Y) : Y := (z.2.1, M.run (z.1.1,z.2.1) (z.1.2,z.2.2))

theorem measurable_apply : Measurable M.apply :=
  measurable_snd.fst.prodMk (M.measurable.comp
    ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)))

theorem preserving : MeasurePreserving M.apply
    ((π.prod (Heat.noise J)).prod (ρ.prod (Heat.noise I))) (ρ.prod (Heat.noise I)) := by
  let μ := Heat.noise J
  let ν := Heat.noise I
  have h₁ := measurePreserving_prodAssoc π μ (ρ.prod ν)
  have h₂ := (MeasurePreserving.id π).prod ((measurePreserving_prodAssoc μ ρ ν).symm _)
  have h₃ := (MeasurePreserving.id π).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := ρ)).prod (MeasurePreserving.id ν))
  have h₄ := (MeasurePreserving.id π).prod (measurePreserving_prodAssoc ρ μ ν)
  have h₅ := (measurePreserving_prodAssoc π ρ (μ.prod ν)).symm _
  have h := (measurePreserving_snd (μ := π) (ν := ρ)).skew_product M.measurable
    (.of_forall fun v => (M.noise v).map_eq)
  exact h.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))

def Sends (F : E → J → ℝ) (G : D → I → ℝ) : Prop :=
  ∀ e d x y, M.run (e,d) (F e + x,y) = G d + M.run (e,d) (x,y)

variable (P : Quantize.Partition B I ρ) {F : E → J → ℝ} {G : D → I → ℝ}

theorem mass (hF : Measurable F) (hG : Measurable G) (h : M.Sends F G) (b : B) :
    (P.law hG).mass b =
      ∫ z in (P.word ∘ M.apply) ⁻¹' {b}, Quantize.weight F z.1
        ∂(π.prod volume).prod (ρ.prod (Heat.noise I)) := by
  let S := P.word ⁻¹' {b}
  have hs : MeasurableSet S := P.measurable (measurableSet_singleton _)
  let g (z : Y) := S.indicator (1 : Y → ℝ) (z.1,G z.1 + z.2)
  have hg : Measurable g :=
    (measurable_one.indicator hs).comp (measurable_fst.prodMk
      ((hG.comp measurable_fst).add measurable_snd))
  have hp := M.preserving (π := π) (ρ := ρ)
  have he : (P.law hG).mass b = ∫ z, g z ∂ρ.prod (Heat.noise I) := by
    refine Eq.trans ?_ (Quantize.transform ρ hG (measurable_one.indicator hs))
    change (∫ z in S, Quantize.weight G z ∂ρ.prod volume) = _
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ S <;> simp [hz]
  rw [he,translated _ _ hF ((P.measurable.comp M.measurable_apply) (measurableSet_singleton _))]
  refine Eq.trans ?_ (integral_congr_ae (f := fun z => g (M.apply z)) (.of_forall fun z => ?_))
  · have ee := integral_map (μ := (π.prod (Heat.noise J)).prod (ρ.prod (Heat.noise I)))
      hp.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
    rw [hp.map_eq] at ee
    exact ee
  · change S.indicator (1 : Y → ℝ) (z.2.1,G z.2.1 + M.run (z.1.1,z.2.1) (z.1.2,z.2.2)) =
      S.indicator 1 (z.2.1,M.run (z.1.1,z.2.1) (F z.1.1 + z.1.2,z.2.2))
    rw [h _ _ _ _]

variable (U : Decoder A (E × (J → ℝ)) (π.prod volume)) (e : Tag.Gain)

def kernel : A → Law B :=
  post (extra U (ρ.prod (Heat.noise I))) (P.measurable.comp M.measurable_apply)
    e (P.law (F := 0) measurable_const)

theorem error (p : Law A) (hF : Measurable F) (hG : Measurable G) (h : M.Sends F G) :
    ∑ b, |(p.bind (M.kernel P U e)).mass b - (P.law hG).mass b| ≤
      2 * e.val + ∫ x, |U.fill p.mass x - Quantize.weight F x| ∂π.prod volume :=
  extra_bound U (ρ.prod (Heat.noise I)) (P.measurable.comp M.measurable_apply) p e
    (P.law (F := 0) measurable_const) _ (Quantize.integrable_weight π hF) (M.mass P hF hG h)

end Blend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
