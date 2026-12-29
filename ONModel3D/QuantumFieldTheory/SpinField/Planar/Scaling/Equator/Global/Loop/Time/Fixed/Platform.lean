module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Pick
import Mathlib.Tactic.Linarith

/-! # Equality of the work of two sweeps with one sloping ray -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

variable {S : Finset Site → ℝ} {M l q H k d e R T : ℝ}
    {f g : ℝ → ℝ → ℝ} {a b c u x y : ℝ}

private theorem central (h : Plateau f a b R d e k)
    (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hR : 0 < R) (hk : 0 ≤ k) (hRk : e ≤ k*R)
    (hT : R ≤ T) (hl : T ≤ l) (hq : 0 < q) (hh : e < H) :
    cutEntropy S (W l q H) (under f b) - cutEntropy S (W l q H) (under f a) -
      core S f a b l q H T ∈ Icc
        (∫ x in Ioc (-l) (-T), level S k l q H d e x)
        (∫ x in Ioc (-l) (-T), level S k (l-2*R) (q+2*R) H d e (x+2*R)) := by
  rw [h.account hs ht hm hR hT hl hq hh,add_sub_cancel_right]
  let J := fun x => ∫ y in Ioc d e, incoming S f a b l q H (Complex.mk x y)
  have hj : IntegrableOn J (Ioc (-l) (-T)) := by
    have hi : Integrable (fun z : ℝ × ℝ => incoming S f a b l q H (Complex.mk z.1 z.2))
        ((volume.restrict (Ioc (-l) (-T))).prod (volume.restrict (Ioc d e))) :=
      Integrable.of_bound ((h.toPath.measurable_incoming S l q H).comp
        Complex.measurableEquivRealProd.symm.measurable).aestronglyMeasurable M
        (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)
    exact hi.integral_prod_left
  have hi : IntegrableOn (column S f a b l q H) (Ioc (-l) (-T)) := by
    refine hj.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨h₁,h₂⟩ := h.distant (hx.2.trans (neg_le_neg hT))
    rw [column,h₁,h₂]
  have hb := level_integrable hm h.rise k l q H (-l) (-T) 0
  simp only [add_zero] at hb
  have hi' := level_integrable hm h.rise k (l-2*R) (q+2*R) H (-l) (-T) (2*R)
  have hd := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -l) (b := -T))).mono
    fun x hx => h.segment hs hm he hR hk hRk (Ioc_subset_Ioc_right (neg_le_neg hT) hx) q H
  exact ⟨integral_mono_ae hb hi (hd.mono fun _ h' => h'.1),
    integral_mono_ae hi hi' (hd.mono fun _ h' => h'.2)⟩

theorem compare {K : ℝ} {V U : ℝ → ℝ → ℝ}
    (hf : Plateau f a b R d e k) (hg : Plateau g c u R d e k)
    (h₀ : f a = g c) (h₁ : f b = g u)
    (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hR : 0 < R) (hk : 0 ≤ k) (hkR : e ≤ k*R)
    (hv : Measurable (Function.uncurry V))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun w => f w x) (V t x) t)
    (hn : ∃ L, ∀ t ∈ Ioo a b, ∀ x, V t x ∈ Icc 0 L)
    (hi : Integrable (Function.uncurry (flux S f V))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Iio 0))))
    (hu : Measurable (Function.uncurry U))
    (hd' : ∀ t ∈ Ioo c u, ∀ x, HasDerivAt (fun w => g w x) (U t x) t)
    (hn' : ∃ L, ∀ t ∈ Ioo c u, ∀ x, U t x ∈ Icc 0 L)
    (hi' : Integrable (Function.uncurry (flux S g U))
      ((volume.restrict (Ioc c u)).prod (volume.restrict (Iio 0)))) :
    work S f V a b = work S g U c u := by
  by_contra hn₀
  let ε := |work S f V a b - work S g U c u| / 4
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn₀)) (by norm_num)
  obtain ⟨T,⟨n,hf'⟩,⟨m,hg'⟩,hT,hp⟩ := ((hf.toPath.core_limit hs hm hv hd hn hi hε).and
    ((hg.toPath.core_limit hs hm hu hd' hn' hi' hε).and ((eventually_ge_atTop R).and
      (pick hs hm he hK hh hR (hf.initial hR) hf.rise k hε)))).exists
  obtain ⟨l,q,H,hl,hq,hH,hH',hb⟩ := hp (max n m)
  obtain ⟨hl',hl₁⟩ := max_lt_iff.mp hl
  obtain ⟨hq',hq₁⟩ := max_lt_iff.mp hq
  have hH₂ := (max_lt_iff.mp hH).1
  have hv' := hf' l q H (max_lt_iff.mp hl').1 (max_lt_iff.mp hq').1 (max_lt_iff.mp hH₂).1
  have hu' := hg' l q H (max_lt_iff.mp hl').2 (max_lt_iff.mp hq').2 (max_lt_iff.mp hH₂).2
  have hq₂ := (hR.trans_le hT).trans hq₁
  have hfa := central hf hs ht hm he hR hk hkR hT hl₁.le hq₂ hH'
  have hga := central hg hs ht hm he hR hk hkR hT hl₁.le hq₂ hH'
  have ha : under f a = under g c := by unfold under; rw [h₀]
  have hbc : under f b = under g u := by unfold under; rw [h₁]
  rw [ha,hbc] at hfa
  change |core S f a b l q H T - work S f V a b| < ε at hv'
  change |core S g c u l q H T - work S g U c u| < ε at hu'
  have hx : |work S f V a b - work S g U c u| < 3*ε := by
    rw [abs_lt] at hv' hu' ⊢
    constructor <;> linarith only [hv'.1,hv'.2,hu'.1,hu'.2,hfa.1,hfa.2,hga.1,hga.2,hb]
  unfold ε at hx
  linarith only [hx,abs_nonneg (work S f V a b - work S g U c u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
