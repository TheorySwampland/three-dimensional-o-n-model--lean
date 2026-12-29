module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Buffer
import Mathlib.Tactic.Linarith

/-! Reflect the upper price in the vertical axis. On extending only the
right wall, remove the entire thin left layer from the conditioning
set. Its right end stays at the right edge of the original probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M δ K : ℝ}

open scoped ComplexConjugate

theorem north_swap (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S)
    (R e l r H : ℝ) : north S R e l r H = north S R e r l H := by
  have h₁ : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ upper l r H ↔ -conj z ∈ upper r l H := by
    filter_upwards with z
    simp only [upper,mem_ofPred_eq,Complex.neg_re,Complex.neg_im,Complex.conj_re,
      Complex.conj_im,neg_neg]
    grind
  have h₂ : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ bar R e ↔ -conj z ∈ bar R e := by
    filter_upwards with z
    simp [bar]
  have h₃ : ∀ᵐ z ∂(volume : Measure ℂ),
      z ∈ upper l r H \ bar R e ↔ -conj z ∈ upper r l H \ bar R e :=
    (h₁.and h₂).mono fun _ h => and_congr h.1 (not_congr h.2)
  have h {A B : Set ℂ} := motion_average (A := A) (B := B) hφ ht (q := fun z => -conj z) flip_motion
  have h₄ := (h₂.and h₃).mono fun _ h => or_congr h.1 h.2
  have hw (l r) := (window_upper l r H).sdiff (window_bar R e)
  rw [north,north,h (hw l r) (hw r l) h₃,
    h ((window_bar ..).union (hw l r)) ((window_bar ..).union (hw r l)) h₄]

theorem north_difference (S : Finset Sweep.Site → ℝ) (hl : R < l)
    (hw : R < W) (hm : W < M) (hh : e < H) :
    north S R e l W H - north S R e l M H =
      charge S (bar R e) (upper l W H \ bar R e) (upper l M H \ upper l W H) := by
  have hx : bar R e ⊆ upper l W H := by
    rintro z ⟨hx,hy,hz⟩
    exact ⟨(neg_lt_neg hl).trans (abs_lt.mp hx).1,(abs_lt.mp hx).2.trans hw,hy,hz.trans hh⟩
  have hu : upper l W H ⊆ upper l M H := fun _ hz =>
    ⟨hz.1,hz.2.1.trans hm,hz.2.2⟩
  have he : (upper l W H \ bar R e) ∪ (upper l M H \ upper l W H) =
      upper l M H \ bar R e := by grind
  rw [Slot.charge_eq S (window_bar ..) ((window_upper ..).sdiff (window_bar ..))
    ((window_upper ..).sdiff (window_upper ..)),north,north,union_assoc,he]
  ring

theorem north_widen (hs : StripEntropy S b) (hl : R < l) (hw : R < W) (hm : W < M) (hh : e < H) :
    north S R e l W H - north S R e l M H ≤
      charge S (upper l R e) (upper l W H \ upper l R e) (upper l M H \ upper l W H) := by
  have hx : upper l R e ⊆ upper l W H := fun _ hz =>
    ⟨hz.1,hz.2.1.trans hw,hz.2.2.1,hz.2.2.2.trans hh⟩
  have hz : bar R e ⊆ upper l R e := fun _ hz =>
    ⟨(neg_lt_neg hl).trans (abs_lt.mp hz.1).1,(abs_lt.mp hz.1).2,hz.2⟩
  rw [north_difference S hl hw hm hh]
  refine (Depth.compare hs.submod (window_bar ..)
    ((window_upper ..).sdiff (window_bar ..)) ((window_upper ..).sdiff (window_upper ..))
    ((window_upper ..).sdiff (window_upper ..)) (window_upper l W H)
    (sdiff_subset_sdiff_right hz) (union_subset (hz.trans hx) sdiff_subset)
    disjoint_sdiff_right).trans_eq ?_
  rw [Slot.charge_eq S (window_upper ..) ((window_upper ..).sdiff (window_upper ..))
    ((window_upper ..).sdiff (window_upper ..)),Slot.charge_eq S (window_upper ..)
    ((window_upper ..).sdiff (window_upper ..)) ((window_upper ..).sdiff (window_upper ..)),
    union_sdiff_cancel hx,union_eq_left.mpr sdiff_subset]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
