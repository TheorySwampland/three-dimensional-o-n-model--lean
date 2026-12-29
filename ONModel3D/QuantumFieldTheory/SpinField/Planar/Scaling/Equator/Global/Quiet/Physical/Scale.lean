module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Pass
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Positive changes of the physical length unit. The subsequence
is unchanged. Only the bounded physical test windows are moved. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Sweep.Site → ℝ}
    {A B : Set ℂ} {s : ℝ} {N : ℕ → ℝ}

theorem dilate_eq (hΩ : ‖Ω‖ = 1) (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z))
    (ha : IsOpen A) (ha' : Bornology.IsBounded A) (hb : IsOpen B) (hb' : Bornology.IsBounded B) :
    mutualInfo Ω (M (s • A)) (M (s • B)) = mutualInfo Ω (M A) (M B) := by
  obtain ⟨v,hv,hv'⟩ := hm
  have adj {X : Set ℂ} (ho : IsOpen X) (hb : Bornology.IsBounded X) :
      M X = UniqueCFT.Geometry.Wedge.conjugate v (M (s • X)) := by
    have hw : Sweep.Window X := ⟨ho.measurableSet,hb⟩
    have hu := hv' (s • X) (ho.smul₀ hs.ne') (hw.magnify hs).bounded
    change M ((fun z => s • z) ⁻¹' (fun z => s • z) '' X) = _ at hu
    rwa [preimage_image_eq _ (smul_right_injective ℂ hs.ne')] at hu
  rw [adj ha ha',adj hb hb']
  simpa only [hv] using (mutualInfo_conjugate v hΩ (M (s • A)) (M (s • B))).symm

theorem magnify_mul (s t : ℝ) (A : Set ℂ) : magnify (s*t) A = magnify s (t • A) := by
  change (s*t) • A = s • t • A
  rw [mul_smul]

theorem scale (h : Curve.PairTransfer S N Ω M) (hΩ : ‖Ω‖ = 1)
    (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z)) :
    Curve.PairTransfer S (fun n => N n * s) Ω M := by
  have gap {X Y : Set ℂ} (hd : Disjoint (closure X) (closure Y)) :
      Disjoint (closure (s • X)) (closure (s • Y)) := by
    rw [closure_smul₀' hs.ne',closure_smul₀' hs.ne',← preimage_smul_inv₀ hs.ne',
      ← preimage_smul_inv₀ hs.ne']
    exact hd.preimage _
  have window {X : Set ℂ} (ho : IsOpen X) (hb : Bornology.IsBounded X) :
      Bornology.IsBounded (s • X) :=
    ((show Sweep.Window X from ⟨ho.measurableSet,hb⟩).magnify hs).bounded
  refine ⟨h.finite,?_,?_⟩
  · intro X Y hx hx' hy hy' hd y he
    have hh := h.lower (hx.smul₀ hs.ne') (window hx hx') (hy.smul₀ hs.ne') (window hy hy')
      (gap hd) y (he.trans_eq (dilate_eq hΩ hs hm hx hx' hy hy').symm)
    simpa only [Curve.pairMean,magnify_mul] using hh
  intro U V X Y hu hv hx hx' hy hy' hi hj hd y he
  have inc {U X : Set ℂ} (h : closure U ⊆ X) : closure (magnify s U) ⊆ s • X := by
    change closure (s • U) ⊆ s • X
    rw [closure_smul₀' hs.ne']
    exact image_mono h
  have hh := h.upper (hu.magnify hs) (hv.magnify hs) (hx.smul₀ hs.ne') (window hx hx')
    (hy.smul₀ hs.ne') (window hy hy') (inc hi) (inc hj) (gap hd) y
    ((dilate_eq hΩ hs hm hx hx' hy hy').trans_lt he)
  simpa only [Curve.pairMean,magnify_mul,show magnify s U = s • U by rfl,
    show magnify s V = s • V by rfl] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
