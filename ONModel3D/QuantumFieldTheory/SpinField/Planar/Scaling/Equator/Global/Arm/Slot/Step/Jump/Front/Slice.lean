module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Profile

/-! # Disintegration along the horizontal advance

At every fixed ordinate the advance parameter is a reflection
and translation of Lebesgue measure. Integration therefore uses the
actual horizontal displacement, with unit Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

variable {f : ℝ → ℝ → ℝ}

theorem on_rectangle (hf : Measurable (Function.uncurry f))
    (hb : ∀ t y, |f t y| ≤ b) (e r : ℝ) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioo (-e) e)).prod (volume.restrict (Ioo (-r) r))) :=
  Integrable.of_bound hf.aestronglyMeasurable b (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact hb p.1 p.2)

theorem disintegrate (hg : Simple R e g) (hf : Measurable (Function.uncurry f))
    (hb : ∀ t y, |f t y| ≤ b) :
    (∫ z in moving R e g, f (mark g z) z.im) =
      ∫ t in Ioo (-e) e, ∫ y in Ioo (-R) R, f t y := by
  let A := moving R e g
  let q := A.indicator (fun z : ℂ => f (mark g z) z.im) ∘ Complex.measurableEquivRealProd.symm
  have ha := window_moving hg
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hm : Measurable (fun z : ℂ => f (mark g z) z.im) :=
    hf.comp ((measurable_mark hg.measurable).prodMk Complex.measurable_im)
  have hi : IntegrableOn (fun z : ℂ => f (mark g z) z.im) A :=
    Integrable.of_bound hm.aestronglyMeasurable b
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _ _)
  have hq : Integrable q (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
        (hi.integrable_indicator ha.measurable)
  rw [← integral_indicator ha.measurable,
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    integral_integral_swap (on_rectangle hf hb e R)]
  change (∫ p, q p ∂volume.prod volume) = _
  rw [integral_prod_symm q hq,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ioo (-R) R
  · rw [indicator_of_mem hy]
    let r := (Ico (-e) e).indicator (fun t => f t y)
    have he (x : ℝ) : q (x,y) = r (g y - x) := by
      simp only [q,A,r,Function.comp_apply,Complex.measurableEquivRealProd_symm_apply,
        moving,indicator,mem_ofPred_eq,mark,abs_lt.mpr hy,true_and]
      congr 1
    simp_rw [he]
    rw [integral_sub_left_eq_self]
    unfold r
    rw [integral_indicator measurableSet_Ico,setIntegral_congr_set Ioo_ae_eq_Ico]
  rw [indicator_of_notMem hy]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have hn : Complex.mk x y ∉ A := fun h => hy (abs_lt.mp h.1)
  exact indicator_of_notMem hn _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
