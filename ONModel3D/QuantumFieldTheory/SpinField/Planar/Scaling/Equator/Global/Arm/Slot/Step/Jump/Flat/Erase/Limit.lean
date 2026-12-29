module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound

/-! Lift the finite charge to the full-depth reading on the straight part of the step.
Bounded convergence applies on the fixed swept rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b L r w t e d K : ℝ}

open scoped Topology

def read (S : Finset Sweep.Site → ℝ) (L r w e : ℝ) (z : ℂ) :=
  inside S (D L r w z.im e) z

theorem measurable_read (S : Finset Sweep.Site → ℝ) (L r w e : ℝ) :
    Measurable (read S L r w e) := by
  refine measurable_inside S (K := fun z : ℂ => D L r w z.im e) ?_ measurable_id'
  have ht : Measurable (fun z : ℂ × ℂ => height r z.1.im e z.2.re) :=
    Measurable.ite (measurableSet_lt (Complex.measurable_re.comp measurable_snd) measurable_const)
      (Complex.measurable_im.comp measurable_fst) measurable_const
  exact (measurableSet_lt measurable_const (Complex.measurable_re.comp measurable_snd)).inter
    ((measurableSet_lt (Complex.measurable_re.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (Complex.measurable_im.comp measurable_snd) ht))

theorem read_integral (hs : SiteBound S b) (L r w e : ℝ) :
    (∫ z in Y L r e, read S L r w e z) =
      ∫ t in Ioo 0 e, ∫ x in Ioo (-L) (-r), p S L r w t e x := by
  let f (z : ℝ × ℝ) := read S L r w e (Complex.mk z.1 z.2)
  have hu : Measurable f :=
    (measurable_read _ _ _ _ _).comp Complex.measurableEquivRealProd.symm.measurable
  have h₁ : IsFiniteMeasure (volume.restrict (Ioo (-L) (-r))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have h₂ : IsFiniteMeasure (volume.restrict (Ico (0:ℝ) e)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ico];exact ENNReal.ofReal_ne_top)
  have hi : Integrable f ((volume.restrict (Ioo (-L) (-r))).prod (volume.restrict (Ico 0 e))) :=
    Integrable.of_bound hu.aestronglyMeasurable b (.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact inside_bound hs _ _)
  rw [← integral_indicator (window_Y L r e).measurable,
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hq : (fun z => (Y L r e).indicator (read S L r w e) (Complex.measurableEquivRealProd.symm z)) =
      (Ioo (-L) (-r) ×ˢ Ico 0 e).indicator f := by
    ext z
    by_cases hz : z ∈ Ioo (-L) (-r) ×ˢ Ico 0 e
    · rw [indicator_of_mem hz,indicator_of_mem (show Complex.measurableEquivRealProd.symm z ∈ Y L r e from hz)]
      rfl
    rw [indicator_of_notMem hz,indicator_of_notMem
      (show Complex.measurableEquivRealProd.symm z ∉ Y L r e from hz)]
  rw [hq]
  rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ico),
    Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hi,setIntegral_congr_set Ioo_ae_eq_Ico]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change inside S (D L r w t e) (Complex.mk x t) = p S L r w t e x
  unfold p
  rw [height,ite_eq_left hx.2]

theorem advance_limit (hs : StripEntropy S b) (hr : 0 < r) (hw : r ≤ w) (he : 0 < e)
    (L : ℝ) :
    Tendsto (fun H : ℝ => average S (D_H L r w e e H) - average S (D_H L r w 0 e H)) atTop
      (𝓝 (∫ t in Ioo 0 e, ∫ x in Ioo (-L) (-r), p S L r w t e x)) := by
  let f (H : ℝ) (z : ℂ) := inside S (D_H L r w z.im e H) z
  have h : Tendsto (fun H => ∫ z in Y L r e, f H z) atTop (𝓝 (∫ z in Y L r e, read S L r w e z)) := by
    have : IsFiniteMeasure (volume.restrict (Y L r e)) :=
      isFiniteMeasure_restrict.mpr (window_Y L r e).bounded.measure_lt_top.ne
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => b)
    · refine .of_forall fun H => Measurable.aestronglyMeasurable ?_
      have hm : MeasurableSet {p : ℂ × ℂ | p.2 ∈ D L r w p.1.im e} := by
        have ht : Measurable (fun z : ℂ × ℂ => height r z.1.im e z.2.re) :=
          Measurable.ite (measurableSet_lt (Complex.measurable_re.comp measurable_snd) measurable_const)
            (Complex.measurable_im.comp measurable_fst) measurable_const
        exact (measurableSet_lt measurable_const (Complex.measurable_re.comp measurable_snd)).inter
          ((measurableSet_lt (Complex.measurable_re.comp measurable_snd) measurable_const).inter
            (measurableSet_lt (Complex.measurable_im.comp measurable_snd) ht))
      exact measurable_inside S (K := fun z : ℂ => D_H L r w z.im e H)
        (hm.inter (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)))
        measurable_id'
    · exact .of_forall fun H => .of_forall fun z => by rw [Real.norm_eq_abs]; exact inside_bound hs.site _ _
    · exact integrable_const _
    exact .of_forall fun z => tendsto_inside hs.submod hs.site
      (fun H => measurable_D_H L r w z.im e H)
      (.of_forall fun _ => inter_subset_left)
      (fun x hx => (eventually_gt_atTop (-x.im)).mono fun H hH =>
        ⟨hx,show -H < x.im by linarith only [hH]⟩) z
  rw [read_integral hs.site] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  exact (advance hs hH hr hw he L).symm


theorem row_integrable (hb : SiteBound S b) (L r w e : ℝ) :
    IntegrableOn (fun t => ∫ x in Ioo (-L) (-r), p S L r w t e x) (Ioo 0 e) := by
  let f (z : ℝ × ℝ) := read S L r w e (Complex.mk z.1 z.2)
  have hm : Measurable f :=
    (measurable_read _ _ _ _ _).comp Complex.measurableEquivRealProd.symm.measurable
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) e)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (Ioo (-L) (-r))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have hi : Integrable f ((volume.restrict (Ioo (-L) (-r))).prod (volume.restrict (Ioo 0 e))) :=
    Integrable.of_bound hm.aestronglyMeasurable b (.of_forall fun _ => by
      rw [Real.norm_eq_abs];exact inside_bound hb _ _)
  refine hi.integral_prod_right.congr (.of_forall fun t => integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change inside S (D L r w t e) (Complex.mk x t) = p S L r w t e x
  unfold p
  rw [height,ite_eq_left hx.2]

theorem limit (hs : StripEntropy S b) (hL : r < L) (hr : 0 < r) (hd : r ≤ d) (he : 0 < e) :
    Tendsto (fun H : ℝ => charge S (Y L r e) (D_H L r r 0 e H) (U r d e H)) atTop
      (𝓝 (∫ t in Ioo 0 e, ∫ x in Ioo (-L) (-r), (p S L r r t e x - p S L r d t e x))) := by
  have hh := (advance_limit hs hr le_rfl he L).sub (advance_limit hs hr hd he L)
  have hi (w : ℝ) := row_integrable hs.site L r w e
  have hsub (t : ℝ) := integral_sub (integrable_p hs.site L r r t e (-L) (-r))
    (integrable_p hs.site L r d t e (-L) (-r))
  simp_rw [hsub,integral_sub (hi r) (hi d)]
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  rw [charge_eq S (window_Y ..) (window_D_H ..) (window_U ..),
    union_comm (Y L r e),finish_Y hH hr le_rfl he,extend_U hL hr hd,extend_U hL hr hd]
  ring


theorem limit_le (hs : StripEntropy S b) (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hL : r < L) (hr : 0 < r)
    (hd : r ≤ d) (he : 0 < e) :
    (∫ t in Ioo 0 e, ∫ x in Ioo (-L) (-r), (p S L r r t e x - p S L r d t e x)) ≤
      2 * e * ∫ s in Ioi r, pressure S (Step.halfDisk s) 0 := by
  have hu := row_integrable hs.site L r r e
  have hv := row_integrable hs.site L r d e
  have hw (t : ℝ) := integral_sub (integrable_p hs.site L r r t e (-L) (-r))
    (integrable_p hs.site L r d t e (-L) (-r))
  have hi : IntegrableOn
      (fun t => ∫ x in Ioo (-L) (-r), (p S L r r t e x - p S L r d t e x)) (Ioo 0 e) := by
    simp_rw [hw]
    exact hu.sub hv
  have hc : IntegrableOn (fun _ : ℝ => 2 * tail S r) (Ioo 0 e) :=
    integrableOn_const (by simp)
  refine (setIntegral_mono_on hi hc measurableSet_Ioo
    (fun _ hx => bound hs hext hφ hK hh hr hL hd hx.2.le)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left he.le,smul_eq_mul]
  unfold tail B
  ring

theorem deep (hs : StripEntropy S b) (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hL : r < L) (hr : 0 < r)
    (hd : r ≤ d) (he : 0 < e) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℝ in atTop,
      charge S (Y L r e) (D_H L r r 0 e H) (U r d e H) ≤
        2 * e * (∫ s in Ioi r, pressure S (Step.halfDisk s) 0) + δ := by
  intro δ hδ
  exact ((limit hs hL hr hd he).eventually
    (gt_mem_nhds ((limit_le hs hext hφ hK hh hL hr hd he).trans_lt
      (lt_add_of_pos_right _ hδ)))).mono fun _ h => h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase
end
