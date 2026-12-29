module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Sweep
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {T R H b : ℝ}

theorem integrable_probe (hs : SiteBound S b) {B : Set ℂ} (hm : MeasurableSet B) (T R : ℝ) :
    IntegrableOn (probeValue S T R B) (X T R) := by
  have : IsFiniteMeasure (volume.restrict (X T R)) :=
    isFiniteMeasure_restrict.mpr (window_X T R).bounded.measure_lt_top.ne
  exact Integrable.of_bound (measurable_probeValue S T R hm).aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs];exact inside_bound hs _ _)

def slice (S : Finset Sweep.Site → ℝ) (T H R y : ℝ) :=
  TwoSided.inside S (D T) (Complex.mk 0 y) -
    TwoSided.inside S (D T ∪ Z H R) (Complex.mk 0 y)

theorem measurable_slice (S : Finset Sweep.Site → ℝ) (T H R : ℝ) :
    Measurable (slice S T H R) := by
  have h (B : Set ℂ) (hm : MeasurableSet B) :
      Measurable (fun y : ℝ => TwoSided.inside S B (Complex.mk 0 y)) :=
    measurable_inside S (K := fun _ => B) (measurable_snd hm)
      (Complex.measurableEquivRealProd.symm.measurable.comp (measurable_const.prodMk measurable_id'))
  exact (h _ (measurable_D T)).sub (h _ ((measurable_D T).union (measurable_Z H R)))

theorem slice_bound (hs : SiteBound S b) (T H R y : ℝ) : ‖slice S T H R y‖ ≤ b+b :=
  (norm_sub_le _ _).trans (add_le_add (by rw [Real.norm_eq_abs];exact inside_bound hs _ _)
    (by rw [Real.norm_eq_abs];exact inside_bound hs _ _))

theorem rectangle (hs : SiteBound S b) (hr : 0 < R) (T H : ℝ) :
    (∫ z in X T R, slice S T H (2*R) z.im) = R * F S T H (2*R) := by
  let f (p : ℝ × ℝ) := slice S T H (2*R) p.2
  have : IsFiniteMeasure (volume.restrict (Ioc (-R) 0)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (Ioo (-T) 0)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have hi : Integrable f ((volume.restrict (Ioc (-R) 0)).prod (volume.restrict (Ioo (-T) 0))) :=
    Integrable.of_bound ((measurable_slice S T H (2*R)).comp measurable_snd).aestronglyMeasurable
      (b+b) (.of_forall fun _ => slice_bound hs ..)
  rw [← integral_indicator (window_X T R).measurable,
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ p, (Ioc (-R) 0 ×ˢ Ioo (-T) 0).indicator f p) = _
  rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
    Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod f hi]
  simp only [f,integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    zero_sub,neg_neg,ENNReal.toReal_ofReal hr.le,smul_eq_mul,F,slice]

theorem slice_le (hs : Submodular S) (hb : SiteBound S b) {z : ℂ} (hz : z ∈ X T R) (H : ℝ) :
    slice S T H (2*R) z.im ≤ probeValue S T R (D T) z - probeValue S T R (D T ∪ Z H R) z := by
  let u := Complex.mk z.re 0
  let w := Complex.mk 0 z.im
  have he : w + u = z := by apply Complex.ext <;> simp [u,w]
  have hd (p : ℂ) : p + u ∈ history (X T R) (D T) (fun a => -a.re) z ↔ p ∈ D T := by
    simp only [history,X,D,mem_union,mem_ofPred_eq,mem_Ioc,mem_Ioo,u,
      Complex.add_re,Complex.add_im,add_zero] at hz ⊢
    grind
  have hz' (p : ℂ) : p+u ∈ history (X T R) (D T ∪ Z H R) (fun a => -a.re) z ↔
      p ∈ D T ∪ Z H (R-z.re) := by
    rw [show history (X T R) (D T ∪ Z H R) (fun a => -a.re) z =
      history (X T R) (D T) (fun a => -a.re) z ∪ Z H R from union_right_comm ..]
    simp only [mem_union,hd,Z,u,mem_ofPred_eq,Complex.add_re,Complex.add_im,add_zero]
    grind
  unfold slice probeValue
  have h₁ := inside_translate S u hd w
  have h₂ := inside_translate S u hz' w
  rw [he] at h₁ h₂
  rw [h₁,h₂]
  exact sub_le_sub_left (inside_antitone hs hb ((measurable_D T).union (measurable_Z H _))
    ((measurable_D T).union (measurable_Z H _))
    (union_subset_union_right _ (fun p h => ⟨by linarith only [hz.1.1,h.1],h.2⟩)) _) _

theorem lower (hs : StripEntropy S b) (hr : 0 < R) (T H : ℝ) :
    R * F S T H (2*R) ≤ (∫ z in X T R, probeValue S T R (D T) z) -
      (∫ z in X T R, probeValue S T R (D T ∪ Z H R) z) := by
  have hd := integrable_probe hs.site (measurable_D T) T R
  have hu := integrable_probe hs.site ((measurable_D T).union (measurable_Z H R)) T R
  rw [← rectangle hs.site hr,← integral_sub hd hu]
  have : IsFiniteMeasure (volume.restrict (X T R)) :=
    isFiniteMeasure_restrict.mpr (window_X T R).bounded.measure_lt_top.ne
  exact setIntegral_mono_on (Integrable.of_bound
    ((measurable_slice S T H (2*R)).comp Complex.measurable_im).aestronglyMeasurable (b+b)
      (.of_forall fun _ => slice_bound hs.site ..)) (hd.sub hu)
    (window_X T R).measurable (fun _ hz => slice_le hs.submod hs.site hz H)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force
end
