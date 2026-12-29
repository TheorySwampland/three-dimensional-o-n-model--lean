module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Inside
import Mathlib.Tactic.Linarith

/-! # Integrate the two corner bounds vertically before moving the cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

variable {S : Finset Site → ℝ} {M l q H k d e R T : ℝ}
    {f g : ℝ → ℝ → ℝ} {a b c u x y : ℝ}

def level (S : Finset Site → ℝ) (k l q H d e x : ℝ) :=
  ∫ y in Ioc d e, cost S k l q H x y

theorem measurable_cost (S : Finset Site → ℝ) (k l q H : ℝ) :
    Measurable (fun z : ℝ × ℝ => cost S k l q H z.1 z.2) := by
  have hs : MeasurableSet {p : ℂ × ℂ | p.2 ∈ roof k p.1.im} := measurableSet_lt
    (Complex.measurable_im.comp measurable_snd)
    ((Complex.measurable_im.comp measurable_fst).sub
      (((Complex.measurable_re.comp measurable_snd).max measurable_const).mul_const k))
  exact (measurable_cutPressure S (window_W l q H) (D := fun z => roof k z.im) hs).comp
    Complex.measurableEquivRealProd.symm.measurable

theorem integrable_cost (hm : SiteBound S M) (k l q H d e x : ℝ) :
    IntegrableOn (cost S k l q H x) (Ioc d e) :=
  Integrable.of_bound ((measurable_cost S k l q H).comp
    (measurable_const.prodMk measurable_id')).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)

theorem level_bound {D : ℝ} (hd : d ≤ e)
    (hc : ∀ y ∈ Ioc d e, |cost S k l q H x y| ≤ D) :
    |level S k l q H d e x| ≤ D*(e-d) := by
  rw [level,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := D) measure_Ioc_lt_top
    (fun _ hy => (Real.norm_eq_abs _).trans_le (hc _ hy))).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le hd]

theorem measurable_level (S : Finset Site → ℝ) (k l q H d e : ℝ) :
    Measurable (level S k l q H d e) :=
  (measurable_cost S k l q H).stronglyMeasurable.integral_prod_right'.measurable

theorem level_integrable (hm : SiteBound S M) (hd : d ≤ e) (k l q H a b u : ℝ) :
    IntegrableOn (fun x => level S k l q H d e (x+u)) (Ioc a b) :=
  Integrable.of_bound ((measurable_level S k l q H d e).comp
    (measurable_id'.add_const _)).aestronglyMeasurable (M*(e-d))
      (.of_forall fun _ => by
        rw [Real.norm_eq_abs]
        exact level_bound hd (fun _ _ => cutPressure_bound hm _ _ _))

theorem Plateau.segment (h : Plateau f a b R d e k)
    (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hR : 0 < R) (hk : 0 ≤ k) (hRk : e ≤ k*R) (hx : x ∈ Ioc (-l) (-R)) (q H : ℝ) :
    column S f a b l q H x ∈ Icc (level S k l q H d e x)
      (level S k (l-2*R) (q+2*R) H d e (x+2*R)) := by
  have hi : IntegrableOn (fun y => incoming S f a b l q H (Complex.mk x y)) (Ioc d e) :=
    Integrable.of_bound ((h.toPath.measurable_incoming S l q H).comp
      (Complex.measurableEquivRealProd.symm.measurable.comp
        (measurable_const.prodMk measurable_id'))).aestronglyMeasurable M
       (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)
  have hband : ∀ᵐ y ∂volume.restrict (Ioc d e), y ∈ Ico d e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne e)]
      with y hy hn
    exact ⟨hy.1.le,hy.2.lt_of_ne hn⟩
  obtain ⟨h₁,h₂⟩ := h.distant hx.2
  rw [column,h₁,h₂]
  exact ⟨integral_mono_ae (integrable_cost hm ..) hi
    (hband.mono fun _ hy => (h.sandwich hs hm he hR hk hRk hx hy q H).1),
    integral_mono_ae hi (integrable_cost hm ..)
      (hband.mono fun _ hy => (h.sandwich hs hm he hR hk hRk hx hy q H).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
