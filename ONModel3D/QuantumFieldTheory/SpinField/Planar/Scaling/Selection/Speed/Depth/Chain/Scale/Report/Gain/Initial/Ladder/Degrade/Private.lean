module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Post

/-! The same comparison holds with extra private randomness
at the output, with its distribution fixed before the input is seen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory
open Recovery.Letter
open Recovery.Letter.Channel (Decoder)
open UniqueCFT.Report (Law)

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {ρ : Measure X} [SigmaFinite ρ]
    (D : Decoder A X ρ) (μ : Measure Y) [IsProbabilityMeasure μ]

def extra : Decoder A (X × Y) (ρ.prod μ) where
  word x := D.word x.1
  measurable := D.measurable.comp measurable_fst
  weight x := D.weight x.1
  integrable := D.integrable.comp_fst μ
  positive := (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := μ)).ae D.positive
  unit a := by
    have h : MeasurableSet (D.word ⁻¹' {a}) := D.measurable (measurableSet_singleton a)
    change (∫ z in Prod.fst ⁻¹' (D.word ⁻¹' {a}), D.weight z.1 ∂ρ.prod μ) = 1
    rw [← integral_indicator (measurable_fst h)]
    change (∫ p, (D.word ⁻¹' {a}).indicator D.weight p.1 ∂ρ.prod μ) = 1
    rw [integral_fun_fst,probReal_univ,one_smul,integral_indicator h,D.unit]

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

theorem extra_bound {k : X × Y → B} (hk : Measurable k)
    (p : Law A) (e : Tag.Gain) (q y : Law B) {f : X → ℝ}
    (hf : Integrable f ρ) (hy : ∀ b, y.mass b = ∫ z in k ⁻¹' {b}, f z.1 ∂ρ.prod μ) :
    ∑ b, |(p.bind (post (extra D μ) hk e q)).mass b - y.mass b| ≤
      2 * e.val + ∫ x, |D.fill p.mass x - f x| ∂ρ := by
  refine (post_bound (extra D μ) hk p e q y (hf.comp_fst μ) hy).trans_eq ?_
  change 2 * e.val + (∫ z, |D.fill p.mass z.1 - f z.1| ∂ρ.prod μ) = _
  rw [integral_fun_fst (fun x => |D.fill p.mass x - f x|),probReal_univ,one_smul]

variable {I E : Type} [Fintype I] [MeasurableSpace E] (π : Measure E)
    [IsProbabilityMeasure π]

open StatisticalMechanics.FixedCenter.Five
open Recovery.Letter.Quantize (transform integrable_weight)

theorem translated {F : E → I → ℝ} (hF : Measurable F)
    {S : Set ((E × (I → ℝ)) × Y)} (hS : MeasurableSet S) :
    (∫ z in S, Quantize.weight F z.1 ∂(π.prod volume).prod μ) =
      ∫ z, S.indicator 1 ((z.1.1,F z.1.1 + z.1.2),z.2) ∂(π.prod (Heat.noise I)).prod μ := by
  have hm : Measurable (S.indicator (1 : (E × (I → ℝ)) × Y → ℝ)) :=
    measurable_one.indicator hS
  let T (z : (E × (I → ℝ)) × Y) := ((z.1.1,F z.1.1 + z.1.2),z.2)
  have hT : Measurable T :=
    (measurable_fst.fst.prodMk ((hF.comp measurable_fst.fst).add
      measurable_fst.snd)).prodMk measurable_snd
  have ht : Integrable (fun z => S.indicator (1 : (E × (I → ℝ)) × Y → ℝ) (T z))
      ((π.prod (Heat.noise I)).prod μ) :=
    by
      change Integrable ((T ⁻¹' S).indicator (fun _ => (1:ℝ))) _
      exact (integrable_const (1:ℝ)).indicator (hT hS)
  rw [← integral_indicator hS,integral_prod_symm _
    (((integrable_weight π hF).comp_fst μ).indicator hS), integral_prod_symm _ ht]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he (x : E × (I → ℝ)) :
      S.indicator (fun p => Quantize.weight F p.1) (x,y) = Quantize.weight F x * S.indicator 1 (x,y) := by
    by_cases hx : (x,y) ∈ S <;> simp [hx]
  simp_rw [he]
  exact transform π hF (hm.comp measurable_prodMk_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
