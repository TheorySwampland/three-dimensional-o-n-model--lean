module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Error

/-! The negative term requires an upper comparison only at the
retained open base. The inner probes and the full slit therefore use
the same subsequence as the ordinary readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter Set
open scoped ENNReal
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open Price (slit)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Sweep.Site → ℝ}
    {A A' T T' B : Set ℂ} {v ε : ℝ} {N : ℕ → ℝ}

theorem gain (h : Curve.PairTransfer S N Ω M) (hN : ∀ n, 0 < N n)
    (hs : Submodular S) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (ho : IsOpen B) (hb : Sweep.Window B)
    (ha : Sweep.Window A) (ht : Sweep.Window T) (hd : Disjoint (A ∪ T) B)
    (ha' : IsOpen A') (ht' : IsOpen T') (hi : A' ⊆ A) (hj : T' ⊆ T)
    (hu : Curve.UpperAt S N Ω M (retain B v))
    (he : ∀ᶠ n in atTop,
      Curve.reading S (N n) (retain B v) (A ∪ T) (B \ retain B v) ≤ ε) :
    chargeAt Ω (M (retain B v)) (join (M (retain B v)) (join (M A') (M T')))
      (M (slit B v)) ≤ ENNReal.ofReal ε := by
  have h₁ := union_subset_union hi hj
  have h₂ := hd.mono_left h₁
  have h₃ := (ha.union ht).bounded.subset h₁
  have h₄ := retain_sub B v
  have h₅ := inner_sub B v
  have hw : Curve.Windows (retain B v) (A' ∪ T') (slit B v) :=
    ⟨retain_open ho v,ha'.union ht',slit_open ho v,hb.bounded.subset h₄,h₃,
      hb.bounded.subset inter_subset_left,h₂.symm.mono_left h₄,
      disjoint_sdiff_self_right.mono_right h₅,h₂.mono_right inter_subset_left⟩
  have h₀ : M (A' ∪ T') = join (M A') (M T') :=
    hc.glue hm.isotone (c := 0) (ha'.union ht') ha' ht' h₃ subset_union_left
      subset_union_right sdiff_subset
  have hf := h.lower_at hΩ hm hc hs hN hw hu
  unfold Curve.Lower Curve.charge Curve.lowerLimit at hf
  rw [h₀] at hf
  refine hf.trans (liminf_le_of_frequently_le' ?_)
  refine Eventually.frequently ?_
  filter_upwards [he] with n hn
  exact ENNReal.ofReal_le_ofReal ((Curve.reading_mono hs (hN n)
    hw.base_window hw.left_window hw.right_window (ha.union ht)
    (hb.sdiff hw.base_window) (hd.mono_right sdiff_subset) h₁ h₅).trans hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
