module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Site

/-! Cropping commutes with each posterior reading up to a uniformly small row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference Residual
open Meet (PositiveScale)
open Reverse (Row lift normAt normAt_nonneg normAt_mono)
open Actual.Update.Dual (Priced)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {y : ℕ → ℝ} {q : Time → Letters A}
    {S : ℕ → ℕ} {F G : ∀ s : Time, Reverse.Row A (S s.1)}
open MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update (Layers average)
open Actual.Update.Ring (Physical Step input span)
open Actual.Update.Dual (reading)
open Meet.Reading (positive)
open Chain.Scale.Report.Gain.Carrier (Decays)

local notation "Ω" => SpinConfiguration 2
variable [Nonempty A] {m S₀ n : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η : ℝ} {hc : Meet.Mixing.Interior K} {κ : ℝ}
    {hq : ∀ i, Lower (q i) κ} {hκ : 0 < κ} {H : Time → Layers A} {S' : ℕ → ℕ}

omit [Nonempty A] in
theorem crop_priced {p : Letters A} {k a : ℕ} {W : Reverse.Row A S₀}
    (h : Update.Dual.Priced p k a 1 W) (hs : n ≤ S₀) :
    Update.Dual.Priced p k a 1 (W.comp (lift hs)) :=
  fun i hi f => h i (hi.trans hs) f

set_option maxHeartbeats 1200000 in
theorem read (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (d k : ℕ) (hk : 2 ≤ k)
    (hy : PositiveScale l y) (hp : Physical ν η)
    (ht : ∀ B > (0:ℝ), ∀ᶠ i in slice l y B, Step ν hc (q i) (q (after i)) η)
    (hs : ∀ i, S' i ≤ S i) (hg : Wide l y S')
    (hf : ∀ B > (0:ℝ), ∀ b : ℕ, ∃ δ > (0:ℝ), ∀ᶠ i in slice l y B,
      Decays (q i) b δ 1 (H i))
    (hw : ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ i in slice l y B,
      Update.Dual.Priced (q (after i)) k a 1 (F i)) :
    Flat l y q S' (fun i =>
      (reading hc (positive (hq i) hκ) d (H i) (F i)).comp (lift (hs i.1)) -
        reading hc (positive (hq i) hκ) d (H i) (crop hs F i)) := by
  refine ⟨max 2 (input d k),le_max_left ..,fun B hB j => ?_⟩
  obtain ⟨δ,hδ,hf⟩ := hf B hB (input d k)
  obtain ⟨a,hw⟩ := hw B hB
  obtain ⟨c,hc',C,_,R,hp⟩ := Update.Dual.result hp m d k a (by omega) hδ zero_lt_one
  let D := 2^a * Reverse.mass a c
  have he := time_limit l y B
  refine ⟨a+3*d+1,?_⟩
  filter_upwards [ht B hB,hf,hw,he.eventually (hg.large hy R),
    he.eventually (hg.payment hy (D/c) j),he.eventually (hg.payment hy (2*(1*C)*span d) j),
    he.eventually hy.pos] with i h₀ h₁ h₂ hR h₃ h₄ h₅
  have h := hs i.1
  have hm := hp hc (positive (hq i) hκ) (positive (hq (after i)) hκ) h₀ h₁ h₂ zero_le_one
  have hn := hp hc (positive (hq i) hκ) (positive (hq (after i)) hκ) h₀ h₁
    (crop_priced h₂ h) zero_le_one
  have hr := pow_nonneg h₅.le j
  refine raise (panel h hr (Update.Ring.span_pos d) hm.1 hn.1 h₄ ?_) hr (le_max_right ..) le_rfl
  intro n hd hl f
  have hx := hm.2 _ hR h n hd hl f
  rw [one_mul] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (near_price hc' hr h₃) (normAt_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
