module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Observation

/-! A strict lower level of a detector against the full outer
commutant is already attained against a bounded open part of a
slightly larger exterior. The probe and exclusion region may
approach their intended boundaries independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : H} {P : Net H} {N : ℕ → ℝ} {S : Finset Sweep.Site → ℝ}
    {A B U V : Set ℂ} {y : ℝ}

theorem bounded_probe (h : Curve.PairTransfer S N Ω (planeNet P))
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet P))
    (ho : Notch.Outer (planeNet P)) (hf : Isolated.ExteriorFinite Ω (planeNet P))
    (ha : IsOpen A) (ha' : Bornology.IsBounded A)
    (hu : IsOpen U) (hu' : Bornology.IsBounded U)
    (hv : IsOpen V) (hv' : V.Nonempty) (hi : closure A ⊆ U) (hj : closure U ⊆ V)
    (hy : y < mutualInfo Ω (planeNet P A) (planeNet P V).commutant) :
    ∃ B : Set ℂ, IsOpen B ∧ Sweep.Window B ∧ B ⊆ (closure U)ᶜ ∧
      Disjoint (closure A) (closure B) ∧ y < mutualInfo Ω (planeNet P A) (planeNet P B) := by
  have h₀ := hi.trans (subset_closure.trans hj)
  have h₁ := hf A V ha ha' hv hv' h₀
  have h₂ : Apart (planeNet P V).commutant (planeNet P A) :=
    anti (hm.isotone (subset_closure.trans h₀))
  obtain ⟨W,hW⟩ := hm.matrix A ha ha'
  have ht := h₁.tendsto_inner_left hΩ h₂.symm (hW.inner Ω)
  obtain ⟨i,h₃⟩ := (ht.eventually_const_lt hy).exists
  have h₄ := (anti (ho hu' hv hv' hj)).trans_eq (VonNeumannAlgebra.commutant_commutant _)
  have h₅ : closure (closure U)ᶜ ⊆ Uᶜ :=
    closure_minimal (compl_subset_compl.mpr subset_closure) hu.isClosed_compl
  have h₆ := disjoint_compl_right.mono hi h₅
  have h₇ := h₆.mono subset_closure subset_closure
  have hi' := hW.subset i
  have hlt := h₃.trans_le ((hW.factor i).mutual_mono hΩ h₄
    ((hm.locality h₇).mono hi' le_rfl))
  by_contra! hn
  refine hlt.not_ge (Short.mutual_le_of_bounded hΩ hm isClosed_closure.isOpen_compl h₇
    (hW.factor i) hi' ?_)
  intro B hb hb' hB
  have hd := h₆.mono_right (closure_mono hB)
  have h₁ := h.finite ha ha' hb hb' hd
  have hs := hm.locality (h₇.mono_right hB)
  rw [mutual_swap hΩ (hs.mono hi' le_rfl)]
  refine ((h₁.swap hΩ hs).mutual_mono hΩ hi').trans ?_
  rw [mutual_swap hΩ hs.symm]
  exact hn B hb ⟨hb.measurableSet,hb'⟩ hB hd

theorem exterior_lower (h : Curve.PairTransfer S N Ω (planeNet P)) (hN : ∀ n, 0 < N n)
    (he : ExteriorMonotone S) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet P))
    (ho : Notch.Outer (planeNet P)) (hf : Isolated.ExteriorFinite Ω (planeNet P))
    (ha : IsOpen A) (ha' : Sweep.Window A) (hb : Sweep.Window B)
    (hu : IsOpen U) (hu' : Sweep.Window U)
    (hv : IsOpen V) (hv' : V.Nonempty) (hi : closure A ⊆ B) (hj : B ⊆ U) (hk : closure U ⊆ V)
    (hy : y < mutualInfo Ω (planeNet P A) (planeNet P V).commutant) :
    ∀ᶠ n in atTop, y < exteriorCost S (magnify (N n) B) (magnify (N n) U) := by
  obtain ⟨W,hw,hw',hi',hd,h₀⟩ := bounded_probe h hΩ hm ho hf ha ha'.bounded hu hu'.bounded
    hv hv' (hi.trans hj) hk hy
  have hh : Disjoint W U := disjoint_compl_left.mono hi' subset_closure
  filter_upwards [h.lower ha ha'.bounded hw hw'.bounded hd y h₀] with n hn
  rw [mean_eq S (hN n) ha' hw'] at hn
  exact hn.trans_le (mutualCost_le_exteriorCost he (ha'.magnify (hN n)) (hw'.magnify (hN n))
    (hb.magnify (hN n)) (hu'.magnify (hN n)) (image_mono (subset_closure.trans hi))
    (image_mono hj) (Curve.scaled_disjoint (hN n) hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
