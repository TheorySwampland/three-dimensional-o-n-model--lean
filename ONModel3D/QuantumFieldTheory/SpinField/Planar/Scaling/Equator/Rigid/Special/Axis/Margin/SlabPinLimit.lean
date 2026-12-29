module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPinIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod

/-! All four choices of pinned time arguments have the same equal-time plane limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open scoped ContDiff Topology

theorem slab_time_average_tendsto {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∫ p : ℝ × ℝ, slabTime n p.1 * slabTime n p.2 * F p) atTop (𝓝 (F 0)) := by
  let w (n : ℕ) (p : ℝ × ℝ) := slabTime n p.1 * slabTime n p.2
  have hmass (n : ℕ) : (∫ p, w n p) = 1 := by
    unfold w
    rw [Measure.volume_eq_prod, integral_prod_mul, slabTime_mass, one_mul]
  have hs : Tendsto (fun n => Function.support (w n)) atTop (𝓝 (0 : ℝ × ℝ)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro U hU
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [slabTime_shrinks ε hε] with n hn
    refine (show Function.support (w n) ⊆ Metric.ball 0 ε from ?_).trans hball
    intro p hp
    change slabTime n p.1 * slabTime n p.2 ≠ 0 at hp
    exact Metric.mem_ball.mpr (max_lt (hn (subset_tsupport _ (left_ne_zero_of_mul hp)))
      (hn (subset_tsupport _ (right_ne_zero_of_mul hp))))
  let : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hc : Continuous (fun p : ℝ × ℝ => F (-p)) := hF.comp continuous_neg
  have hv : Tendsto (fun x : ℕ × (ℝ × ℝ) => F (-x.2))
      ((atTop : Filter ℕ) ×ˢ 𝓝 (0 : ℝ × ℝ)) (𝓝 (F 0)) := by
    simpa only [Function.comp_def, neg_zero] using (hc.tendsto (0 : ℝ × ℝ)).comp
      (tendsto_snd : Tendsto (Prod.snd : ℕ × (ℝ × ℝ) → ℝ × ℝ) _ _)
  have h := MeasureTheory.convolution_tendsto_right (μ := (volume : Measure (ℝ × ℝ)))
    (φ := w) (g := fun _ p => F (-p)) (k := fun _ => (0 : ℝ × ℝ))
    (.of_forall fun n p => mul_nonneg (slabTime_nonneg n p.1) (slabTime_nonneg n p.2))
    (.of_forall hmass) hs (.of_forall fun _ => hc.aestronglyMeasurable) hv tendsto_const_nhds
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg, smul_eq_mul, w]
    using h

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {q : ℝ} {f g : Plane → ℝ}

theorem slab_pin_integral_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hq : 0 < q) (h2 : q < 2)
    (hy : 0 < line Q 1) (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (b c : Bool) :
    Tendsto (fun n => ∫ x : Point 2 × Point 2,
      Magnetic.kernel Q 2 ![0,0] ![pinPoint b x.1,pinPoint c x.2] *
        slabTest n hf hfc x.1 * slabTest n hg hgc x.2) atTop (𝓝 (Transfer.planePair Q f g 0)) := by
  have ht := Transfer.planePair_continuous hν hS hp hQ hq h2 hy hmajor
    hf.continuous hg.continuous hfc hgc
  have hh : Continuous (fun p : ℝ × ℝ => pinTime c p.2 - pinTime b p.1) :=
    ((continuous_pinTime c).comp continuous_snd).sub ((continuous_pinTime b).comp continuous_fst)
  have ha := slab_time_average_tendsto (ht.comp hh)
  have hzero (e : Bool) : pinTime e 0 = 0 := by cases e <;> rfl
  simp only [Function.comp_def, Prod.fst_zero, Prod.snd_zero, hzero, sub_zero] at ha
  exact ha.congr fun n => (slab_pin_integral hν hS hp hQ hq h2 hy hmajor hf hfc hg hgc b c n n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
