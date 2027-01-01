module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Adjust
import Mathlib.Tactic.Linarith

/-! The angular dividing line cannot reverse an exterior inclusion. At a change of sign it would cut the active part on the wrong side of the chord. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace

variable {a h j r s t u v y ξ η τ ε b : ℝ} {x : Space}
variable {p e : ℝ → ℝ} {I : Set ℝ} {A B : ℝ → Prop}

/-- Bounds on both sides of one moving support, with monotonicity
on the exterior side of the chord. -/
structure Rule (p : ℝ → ℝ) (a : ℝ) (x : Space) (I : Set ℝ) (A : ℝ → Prop) : Prop where
  inside : ∀ r ∈ I, A r → Low a (p r) x
  outside : ∀ r ∈ I, ¬ A r → High a (p r) x
  grows : ∀ r ∈ I, ∀ s ∈ I, r < s → 0 < gap a x → A r → A s

namespace Rule

theorem support (hp : Falling p) (he : Tight (scale a x) e)
    (hi : I ⊆ widths) (ha : ∀ r ∈ I, A r ↔ p r*gap a x + e r < x 2) :
    Rule p a x I A where
  inside r hr ht := low he (hi hr) ((ha r hr).mp ht)
  outside r hr ht := high he (hi hr) (mt (ha r hr).mpr ht)
  grows r hr s hs hlt hd h := by
    have h₁ := (ha r hr).mp h
    refine (ha s hs).mpr ?_
    by_contra h₂
    have h₃ := middle (hp.range r (hi hr)) (low he (hi hr) h₁)
      (high he (hi hs) h₂) (hp.range s (hi hs))
    linarith only [h₁,h₂,decrease hp he (hi hr) (hi hs) hlt hd h₃,
      mul_pos (sub_pos.mpr hlt) hd]

theorem replace (h : Rule p a x I A) (he : ∀ r ∈ I, A r ↔ B r) :
    Rule p a x I B where
  inside r hr hb := h.inside _ hr ((he r hr).mpr hb)
  outside r hr hb := h.outside _ hr (mt (he r hr).mp hb)
  grows r hr s hs hlt hd hb := (he s hs).mp
    (h.grows _ hr _ hs hlt hd ((he r hr).mpr hb))

theorem both (h : Rule p a x I A) (k : Rule p a x I B) :
    Rule p a x I (fun r => A r ∧ B r) where
  inside _ hr ht := h.inside _ hr ht.1
  outside _ hr ht := (not_and_or.mp ht).elim (h.outside _ hr) (k.outside _ hr)
  grows _ hr _ hs hlt hd ht :=
    ⟨h.grows _ hr _ hs hlt hd ht.1,k.grows _ hr _ hs hlt hd ht.2⟩

theorem either (h : Rule p a x I A) (k : Rule p a x I B) :
    Rule p a x I (fun r => A r ∨ B r) where
  inside _ hr ht := ht.elim (h.inside _ hr) (k.inside _ hr)
  outside _ hr ht := h.outside _ hr fun h => ht (.inl h)
  grows _ hr _ hs hlt hd ht :=
    ht.imp (h.grows _ hr _ hs hlt hd) (k.grows _ hr _ hs hlt hd)

theorem gate (h : Rule p a x I A) (k : Rule p a x I B)
    (hi : I.OrdConnected) (hc : ContinuousOn e I)
    (hz : ∀ r ∈ I, B r → ¬A r → e r = 0 → gap a x < 0) :
    Rule p a x I (fun r => A r ∨ (B r ∧ 0 < e r)) where
  inside _ hr ht := ht.elim (h.inside _ hr) fun h => k.inside _ hr h.1
  outside _ hr ht := h.outside _ hr fun h => ht (.inl h)
  grows r hr s hs hlt hd ht := by
    by_cases ha : A s
    · exact .inl ha
    have hh := ht.resolve_left (mt (h.grows _ hr _ hs hlt hd) ha)
    have hk := k.grows _ hr _ hs hlt hd hh.1
    refine .inr ⟨hk,?_⟩
    by_contra! he
    have hu : Icc r s ⊆ I := hi.out hr hs
    obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' hlt.le (hc.mono hu)
      (show 0 ∈ Icc _ _ from ⟨he,hh.2.le⟩)
    have hB : B b := hb.1.eq_or_lt.elim (fun h => h ▸ hh.1)
      (fun h => k.grows _ hr _ (hu hb) h hd hh.1)
    have hA : ¬A b := hb.2.eq_or_lt.elim (fun h => h.symm ▸ ha)
      (fun h' => mt (h.grows _ (hu hb) _ hs h' hd) ha)
    exact (hz b (hu hb) hB hA hb').not_ge hd.le

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
