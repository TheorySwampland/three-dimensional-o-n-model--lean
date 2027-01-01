module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Trade

/-! Move the varied site to the root summing over the common bulk and account for both exterior remainders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset UniqueCFT.Report Reference
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k a l w N d : ℕ} {f g : Word X s → ℝ} {P : Precision}
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {D W : Word X N → ℝ}
local notation "μ" => p N
local notation "b₀" => terminal y
local notation "r₀" => predictor (p N) y hq
local notation "f₀" => placed f N 0
local notation "g₀" => placed g N 0

theorem exchange (hf : Tilt P a w D f) (hg : Tilt P a w W g)
    (h : FrameAt P p y hq k (d+1) s l a w N) (hh : Homogeneous q) :
    Turn P hh hq k N (24*(d+2)+12) (r₀ (difference μ D W f₀ b₀ g₀ d)) := by
  have hk := h.layout.order
  have ht := (hf.trade h hh hg.cell).neg
  rw [neg_sub] at ht
  obtain ⟨U,hU,hu,hD⟩ := hf.split
  obtain ⟨V,hV,hv,hW⟩ := hg.split
  have h₁ := hf.disjoint h (Z := U) (W := g₀)
    (fun x => (hu x).trans (P.pow_mono (by decide)))
    (placed_bound (P.pow_pos 12).le (fun x => (hg.cell x).trans (P.pow_mono (by decide))) N 0)
    (.inl ⟨hU.lower h.layout.levels.2.2.2.2.1,central_read g⟩)
  have h₂ := hf.disjoint h (Z := f₀) (W := V)
    (placed_bound (P.pow_pos 11).le (fun x => (hf.cell x).trans (P.pow_mono (by decide))) N 0)
    (fun x => (hv x).trans (P.pow_mono (by decide)))
    (.inr ⟨central_read f,hV.lower h.layout.levels.2.2.2.2.1⟩)
  have h₃ := (h.send N).turn_direct (hh := hh) hk
    (F := singleSlot μ b₀ d D f₀ W) (G := singleSlot μ b₀ d D f₀ (bulk a g))
    (P := P) (i := 24*(d+2)+4) (by
      rw [hW,singleSlot_test]
      simpa only [Pi.add_apply,add_sub_cancel_left] using h₂)
  have h₄ := (h.send N).turn_direct (hh := hh) hk
    (F := singleSlot μ b₀ d D D g₀) (G := singleSlot μ b₀ d D (bulk a f) g₀)
    (P := P) (i := 24*(d+2)+4) (by
      rw [hD,singleSlot_add]
      rw [hD] at h₁
      simpa only [Pi.add_apply,add_sub_cancel_left] using h₁)
  rw [difference_swap]
  change Turn P hh hq k N _
    (r₀ (fun x => singleSlot μ b₀ d D f₀ W x - singleSlot μ b₀ d D D g₀ x))
  rw [(h.send N).prediction_sub]
  have h₅ := h₄.neg
  rw [neg_sub] at h₅
  exact ((h₃.chain ht hk).chain h₅ hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
