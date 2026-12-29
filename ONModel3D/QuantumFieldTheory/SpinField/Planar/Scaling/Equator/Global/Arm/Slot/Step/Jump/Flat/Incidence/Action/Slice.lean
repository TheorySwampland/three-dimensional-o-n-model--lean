module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Lower
import Mathlib.Tactic.Ring

/-! Horizontal displacement parametrizes the moving lower front with unit Jacobian.
The half-open time range becomes an open interval under integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {b T H m A B p q : ℝ}
    {f : ℝ → ℝ → ℝ} {mark : ℂ → ℝ} {z : ℂ}

namespace Advance

variable {g : ℝ → ℝ}

theorem field (S : Finset Sweep.Site → ℝ) (T H m : ℝ) (hg : Measurable g) :
    Measurable (fun z => inside S (J T H m (time m z) g) z) := by
  refine measurable_inside S (K := fun z => J T H m (time m z) g) ?_ measurable_id'
  have hm : Measurable (fun z : ℂ × ℂ => z.2.im) := Complex.measurable_im.comp measurable_snd
  exact ((measurableSet_lt measurable_const hm).inter
    ((measurableSet_lt hm measurable_const).inter
      (measurableSet_lt (((measurable_time m).comp measurable_fst).neg.sub
        (measurable_const.mul hm)) (Complex.measurable_re.comp measurable_snd)))).union
      (measurable_snd (measurable_U H hg))

theorem joint (S : Finset Sweep.Site → ℝ) (T H m : ℝ) (hg : Measurable g) :
    Measurable (Function.uncurry (fun t => pNeg S T H m t g)) := by
  have he : Function.uncurry (fun t => pNeg S T H m t g) =
      (fun z => inside S (J T H m (time m z) g) z) ∘
        (fun w : ℝ × ℝ => Complex.mk (-w.1 - m*w.2) w.2) := by
    ext w
    change inside S (J T H m w.1 g) _ = inside S (J T H m
      (-m*w.2 - (-w.1 - m*w.2)) g) _
    rw [show -m*w.2 - (-w.1 - m*w.2) = w.1 by ring]
  rw [he]
  exact (field S T H m hg).comp (Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_fst.neg.sub (measurable_const.mul measurable_snd)).prodMk measurable_snd))

theorem rectangle (hb : SiteBound S b) (hg : Measurable g) (T H m A B : ℝ) :
    Integrable (Function.uncurry (fun t => pNeg S T H m t g))
      ((volume.restrict (Ioo A B)).prod (volume.restrict (Ioo (-T) 0))) :=
  Integrable.of_bound (joint S T H m hg).aestronglyMeasurable b (.of_forall fun _ => by
    rw [Real.norm_eq_abs]
    exact inside_bound hb _ _)

theorem slice (hb : SiteBound S b) (hg : Measurable g) (T H m A B : ℝ) :
    (∫ z in band T m A B, inside S (J T H m (time m z) g) z) =
      ∫ t in Ioo A B, ∫ y in Ioo (-T) 0, pNeg S T H m t g y := by
  let E := band T m A B
  let G := fun z => inside S (J T H m (time m z) g) z
  let R := E.indicator G ∘ Complex.measurableEquivRealProd.symm
  have hw := window_band T m A B
  have : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr hw.bounded.measure_lt_top.ne
  have hi : IntegrableOn G E :=
    Integrable.of_bound (field S T H m hg).aestronglyMeasurable b
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hb _ _)
  have hr : Integrable R (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
      (hi.integrable_indicator hw.measurable)
  rw [← integral_indicator hw.measurable,
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    integral_integral_swap (rectangle hb hg T H m A B)]
  change (∫ z, R z ∂volume.prod volume) = _
  rw [integral_prod_symm R hr,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ioo (-T) 0
  · rw [indicator_of_mem hy]
    let r := (Ico A B).indicator (fun t => pNeg S T H m t g y)
    have he (x : ℝ) : R (x,y) = r (-m*y - x) := by
      have h₁ : (-B - m*y < x ∧ x ≤ -A - m*y) ↔ -m*y - x ∈ Ico A B := by
        rw [mem_Ico,neg_mul]
        grind
      simp only [R,E,r,G,Function.comp_apply,Complex.measurableEquivRealProd_symm_apply,
        band,indicator,mem_ofPred_eq,hy,true_and,h₁,pNeg,time]
      rw [show -(-m*y-x) - m*y = x by ring]
      split_ifs <;> rfl
    simp_rw [he]
    rw [integral_sub_left_eq_self]
    unfold r
    rw [integral_indicator measurableSet_Ico,setIntegral_congr_set Ioo_ae_eq_Ico]
  rw [indicator_of_notMem hy]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have hn : Complex.mk x y ∉ E := fun h => hy h.1
  exact indicator_of_notMem hn _

end Advance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
