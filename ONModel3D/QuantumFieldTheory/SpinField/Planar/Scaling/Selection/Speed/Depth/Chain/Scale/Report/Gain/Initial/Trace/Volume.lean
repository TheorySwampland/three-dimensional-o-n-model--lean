module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Shared
import Mathlib.Tactic.Positivity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Entire

/-! Simultaneous full-box coverage with an optional stationary comparison law. Choose the screening threshold before the letter alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Meet.Reading (record)
open NonGaussian (betaChi)
open Real

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m M : ℕ} {r : Route A (Word A m)}
    {η κ d Q α D : ℝ} {p q : ℕ → Letters A}

namespace Rate

variable {u : Rate ν η M}

theorem entire_mixed (hm : 1 ≤ m) (hκ : 0 < κ)
    (hf : Frame r.length (radius m r.length (u.h d)) (u.h d) d Q)
    (hs : Screening ν η (u.h d) (u.error d)) (ha : Paid ν (u.whole d) r)
    (hw : Fits (u.whole d) α D) (hp : Leading ν m r η κ α D (fun _ => True) (u.h d) p)
    (hq : Backed ν m r η κ (u.h d) q)
    {W : Finset Site} (hW : W ⊆ box (outer d)) :
    ∃ k : ℕ, Cover p q (radius m r.length (u.h d)) (u.h d) (record (p 0) (q 0) W)
      (length r.length (u.h d) W) (d^(6*(M:ℝ))) 0 0 k := by
  have a := schedule (u := u) hm hf.pos hs ha
  have hb := a.mixed (b := .volume) hw (u.whole_guarded r d) hκ hp hq (fun _ _ => unit ..)
    (hW.trans (Critical.Cut.box_subset hf.reaches)) (hf.fits hW)
  exact ⟨_,Built.full hb⟩

end Rate

/-- The largest box needed by reflection, with a logarithmic local volume and depth. -/
theorem full_mixed (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A],
    ∀ (m : ℕ), 1 ≤ m → ∀ (r : Route A (Word A m)) {η κ α D : ℝ},
    η ≤ δ → 0 < κ → 0 < α → 0 < D →
    ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ j K : ℕ,
      (K:ℝ) ≤ C*(1-log d) ∧ (((2*j+1:ℕ):ℝ)^3) ≤ C*(1-log d)^J ∧
      ∀ p q : ℕ → Letters A, Leading ν m r η κ α D (fun _ => True) K p →
      Backed ν m r η κ K q →
      ∃ (N : ℝ) (k : ℕ), N ≤ C*(1-log d)^J*d^(-(1/10:ℝ)) ∧
        Cover p q j K (record (p 0) (q 0) (box (8*⌊d^(-(1/30:ℝ))⌋₊))) N (d^6) 0 0 k := by
  obtain ⟨δ,hδ,h⟩ := mixed_rates hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ m hm r η κ α D hη hκ hα hD
  obtain ⟨u,hw⟩ := h hη hα hD 1
  obtain ⟨C,hC,J,hF⟩ := u.layout m r.length
  refine ⟨C,hC,J,?_⟩
  filter_upwards [hF,u.screen,u.whole_paid r,hw] with d hf hs ha hw
  obtain ⟨hlin,hf⟩ := hf
  refine ⟨radius m r.length (u.h d),u.h d,hlin,?_,?_⟩
  · simpa only [volume,Nat.cast_pow] using hf.volume
  intro p q hp hq
  obtain ⟨k,hk⟩ := Rate.entire_mixed (u := u) hm hκ hf hs ha hw hp hq (W := box (outer d)) Subset.rfl
  have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hf.pos hf.small
    (by norm_num : -(1/10:ℝ) ≤ 0)
  refine ⟨_,k,hf.bill h₁ (outer_size hf.pos hf.small),?_⟩
  rw [show 6*(((1:ℕ):ℝ)) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hk
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
