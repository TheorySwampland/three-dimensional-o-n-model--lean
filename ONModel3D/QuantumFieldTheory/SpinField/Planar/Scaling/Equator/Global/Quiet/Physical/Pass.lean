module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit.Definition
public import UniqueCFT.Entropy.Curve.Lower
import UniqueCFT.Entropy.Pulse.Increment

/-! At regular ratios, arbitrary choices on the two boundaries give
the same ordinary limit. With a fixed countable family of probes one
can also recover the smaller partner of a conditional increment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Time.Lower.Contact (index)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Sweep.Site → ℝ}
    {A B : ℝ → Set ℂ} {X Y : Set ℂ} {κ : ℝ} {N : ℕ → ℝ}

theorem pair_limit (h : Curve.PairTransfer S N Ω M) (hN : ∀ n, 0 < N n)
    (hs : Submodular S) (ha : Nested A) (hb : Nested B)
    (hd : domain A B κ) (hr : Regular Ω M A B κ)
    (hx : Sweep.Window X) (hy : Sweep.Window Y)
    (hx₁ : A κ ⊆ X) (hy₁ : B κ ⊆ Y)
    (hx₂ : X ⊆ closure (A κ)) (hy₂ : Y ⊆ closure (B κ)) :
    Tendsto (fun n => mutualCost S (magnify (N n) X) (magnify (N n) Y)) atTop
      (𝓝 (mutualInfo Ω (M (A κ)) (M (B κ)))) := by
  have ha' := ha.window hd.1
  have hb' := hb.window hd.1
  refine tendsto_order.mpr ⟨fun y hy' => ?_,fun y hy' => ?_⟩
  · filter_upwards [h.lower (ha.opened hd.1) ha'.bounded (hb.opened hd.1) hb'.bounded
      hd.2 y hy'] with n hn
    rw [mean_eq S (hN n) ha' hb'] at hn
    exact hn.trans_le (scaled_mono hs (hN n) ha' hb' hx hy hx₁ hy₁ (hd.2.mono hx₂ hy₂))
  obtain ⟨s,hsk,hd',hy'⟩ := hr hd y hy'
  have hi := (closure_minimal hx₂ isClosed_closure).trans (ha.inside hd'.1 hd.1 hsk)
  have hj := (closure_minimal hy₂ isClosed_closure).trans (hb.inside hd'.1 hd.1 hsk)
  filter_upwards [h.upper hx hy (ha.opened hd'.1) (ha.window hd'.1).bounded
    (hb.opened hd'.1) (hb.window hd'.1).bounded hi hj hd'.2 y hy'] with n hn
  rwa [mean_eq S (hN n) hx hy] at hn

theorem Probed.upper (hr : Probed Ω M B κ) (h : Curve.PairTransfer S N Ω M)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hb : Nested B) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Curve.UpperAt S N Ω M (B κ) := by
  intro X Y hx hy hy' hi hd y he
  obtain ⟨p,hp,hp'⟩ := index hy hx.bounded.isCompact_closure hi
  have hs := subset_closure.trans hp'
  have h₀ := hm.locality (hd.mono subset_closure subset_closure)
  have h₁ := h.finite hy hy' (hb.opened hκ) (hb.window hκ).bounded hd
  have h₂ : mutualInfo Ω (M (probeBase p)) (M (B κ)) < y := by
    rw [mutual_swap hΩ h₀] at he
    rw [mutual_swap hΩ (h₀.mono (hm.isotone hs) le_rfl)]
    exact ((h₁.swap hΩ h₀).mutual_mono hΩ (hm.isotone hs)).trans_lt he
  obtain ⟨s,hsk,hd',h'⟩ := hr p ⟨hκ,hd.mono_left (hp'.trans subset_closure)⟩ y h₂
  exact h.upper hx (hb.window hκ) (isOpen_probeBase p) (hy'.subset hs) (hb.opened hd'.1)
    (hb.window hd'.1).bounded hp (hb.inside hd'.1 hκ hsk) hd'.2 y h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
