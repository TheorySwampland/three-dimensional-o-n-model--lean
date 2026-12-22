module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Primitive

/-! A first absolute time mark amounts to one extra primitive at the marked site for each occurrence of that vertex. The statement allows an arbitrary measurable terminal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
variable {I : Type} [DecidableEq I] {q r : I → ℝ} {a b : I} {u v : List I}
    {F H : (I → ℝ) → ℝ≥0∞}

open Set

theorem triangle_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    (∫⁻ s in Ioo 0 R, ∫⁻ t in Ioo 0 s, f t) =
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal (R-t) * f t := by
  let A (s t : ℝ) := if t < s then f t else 0
  have hm : Measurable (Function.uncurry A) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (hf.comp measurable_snd)
      measurable_const
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := volume.restrict (Ioo 0 R))
    (ν := volume.restrict (Ioo 0 R)) (f := A) hm.aemeasurable).trans ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have he : A s = (Iio s).indicator f := by funext t; simp [A,Set.indicator]
    rw [he,setLIntegral_indicator measurableSet_Iio]
    have hu : Iio s ∩ Ioo 0 R = Ioo 0 s := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩
    rw [hu]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he : (fun s => A s t) = (Ioi t).indicator (fun _ => f t) := by
    funext s
    simp [A,Set.indicator]
  rw [he,setLIntegral_indicator measurableSet_Ioi]
  have hu : Ioi t ∩ Ioo 0 R = Ioo t R := by
    ext s
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩
  rw [hu,setLIntegral_const,Real.volume_Ioo,mul_comm]

theorem twice (a : I) (hf : Measurable F) (q : I → ℝ) :
    primitive a (primitive a F) q =
      ∫⁻ s in Ioo 0 (q a), ENNReal.ofReal (q a - s) * F (Function.update q a s) := by
  simp only [primitive,Function.update_self,Function.update_idem]
  exact triangle_integral (hf.comp (measurable_change a q)) _

def spend (x : I) (T : ℝ) (F : (I → ℝ) → ℝ≥0∞) (q : I → ℝ) :=
  ENNReal.ofReal (T - q x) * F q

omit [DecidableEq I] in
theorem measurable_spend (x : I) (T : ℝ) (hf : Measurable F) :
    Measurable (spend x T F) :=
  ((measurable_const.sub (measurable_pi_apply x)).ennreal_ofReal).mul hf

theorem primitive_spend (x : I) (hf : Measurable F) {T : ℝ} (ht : q x ≤ T) :
    primitive x (spend x T F) q = spend x T (primitive x F) q +
      primitive x (primitive x F) q := by
  have hm : Measurable (fun t => F (Function.update q x t)) := hf.comp (measurable_change x q)
  rw [twice _ hf,spend,primitive,primitive,
    ← lintegral_const_mul _ hm,← lintegral_add_left (hm.const_mul _)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [spend,Function.update_self,← add_mul,← ENNReal.ofReal_add
    (sub_nonneg.mpr ht) (sub_nonneg.mpr hs.2.le),sub_add_sub_cancel]

theorem primitive_other (he : a ≠ b) (hf : Measurable F) (T : ℝ) (q : I → ℝ) :
    primitive a (spend b T F) q = spend b T (primitive a F) q := by
  simp only [primitive,spend,Function.update_of_ne (Ne.symm he)]
  exact lintegral_const_mul _ (hf.comp (measurable_change a q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
