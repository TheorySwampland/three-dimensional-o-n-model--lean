module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Record
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut.Finite
import UniqueCFT.Entropy.Inner.Crown.Average
import Mathlib.Tactic.Linarith

/-! Control the error of cutting a fixed base in a common pure box.
Both arms of the conditional information are put on the same side
for the error estimate. Only the two narrow pieces need a record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open UniqueCFT.Geometry.Crown.Layout (integrable_cmi)
open Loop.Probe.Straight.Crown (frame_limit clip_eventually)
open Window.Pulse
open Arm.Slot (charge chain chain_left charge_nonneg)

variable {S : Finset Sweep.Site → ℝ} {A B T W Z Y U D : Set ℂ}

theorem change_le (hs : Submodular S) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (ht : Sweep.Window T) (hw : Sweep.Window W) (h₁ : Disjoint A B)
    (h₂ : Disjoint T B) (h : W ⊆ B) :
    |charge S A B T - charge S A (B \ W) T| ≤ charge S (A ∪ T) (B \ W) W := by
  have h₃ := hb.sdiff hw
  have h₄ := h₁.mono_right h
  have h₅ := h₂.mono_right h
  have he := chain S ha h₃ hw ht
  rw [sdiff_union_of_subset h,union_comm W T,chain S ha h₃ ht hw] at he
  have hc := chain_left S ha ht h₃ hw
  have hd := chain_left S ht ha h₃ hw
  rw [union_comm T A] at hd
  have i₁ := charge_nonneg (H := B \ W) hs ha hw h₄
  have i₂ := charge_nonneg (H := B \ W) hs ht hw h₅
  have i₃ := charge_nonneg (H := B \ W ∪ A) hs ht hw h₅
  have i₄ := charge_nonneg (H := B \ W ∪ T) hs ha hw h₄
  exact abs_le.mpr ⟨by linarith only [he,hc,i₃,i₄],by linarith only [he,hd,i₁,i₂]⟩

variable {δ : ℝ}

private theorem finite {Ω A B W U Y : Finset Sweep.Site}
    {F : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    (h : Law Ω F) (ha : A ⊆ Ω) (hb : B ⊆ Ω) (hab : Disjoint A B)
    (hw : W ⊆ B) (hy : Y ⊆ B \ W) (hu : U ⊆ W)
    (h₁ : info F Y (W \ U) (Ω \ B) ≤ δ)
    (h₂ : info F Y U (A ∪ ((B \ W) \ Y)) ≤ δ) :
    cmi (F ∅) A (B \ W) W ≤ cmi (F ∅) A (B \ Y) Y + (δ+δ) := by
  let X := Ω \ (A ∪ B)
  have hp : PureOn (F ∅) Ω := by simpa using h.pure ∅ (Finset.empty_subset Ω)
  have eq {P : Finset Sweep.Site} (hP : P ⊆ B) :
      cmi (F ∅) A (B \ P) P = cmi (F ∅) A X P := by
    apply hp.cmi_dual
    all_goals grind [Finset.disjoint_left]
  have h₀ := Rim.Cut.read h ha (Finset.empty_subset _) hb disjoint_bot_right hab
    disjoint_bot_left hw hy hu (X := X) (by simp [X])
  rw [show X ∪ A = Ω \ B by unfold X; grind [Finset.disjoint_left],
    Finset.union_empty] at h₀
  rw [eq hw,eq (hy.trans Finset.sdiff_subset)]
  exact h₀.trans (add_le_add le_rfl (add_le_add h₁ h₂))

theorem after {Λ : ℕ → Finset Sweep.Site}
    {F : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ} {v : ℝ}
    (h : Tube.Box S Λ F) (hz : Sweep.Window Z) (hb : Sweep.Window B)
    (hw : Sweep.Window W) (hy : Sweep.Window Y) (hd : Sweep.Window D)
    (hzb : Disjoint Z B) (hwb : W ⊆ B) (hwd : W ⊆ D)
    (hyb : Y ⊆ B \ W) (hu : U ⊆ W)
    (h₁ : ∀ z ∈ W \ U, ∀ w ∈ Bᶜ, v ≤ dist z w)
    (h₂ : ∀ z ∈ U, ∀ w ∈ Z ∪ ((B \ W) \ Y), v ≤ dist z w)
    (hr : ∀ᵐ ω ∂Sweep.law, ∀ᶠ k in atTop, ∀ P Q : Finset Sweep.Site,
      P ⊆ sites ω D → P ⊆ Λ k \ sites ω Y → Q ⊆ Λ k \ sites ω Y →
        (∀ i ∈ P, ∀ j ∈ Q, v ≤ ‖position ω i - position ω j‖) →
          info (F k) (sites ω Y) P Q ≤ δ) :
    charge S Z (B \ W) W ≤ charge S Z (B \ Y) Y + (δ+δ) := by
  have hi := integrable_cmi S hz (hb.sdiff hy) hy
  have hj : Integrable (fun _ => δ+δ) Sweep.law := integrable_const _
  refine le_trans (integral_mono_ae (integrable_cmi S hz (hb.sdiff hw) hw) (hi.add hj) ?_) ?_
  · filter_upwards [hr] with ω hω
    apply le_of_tendsto_of_tendsto (frame_limit h hz (hb.sdiff hw) hw ω)
      ((frame_limit h hz (hb.sdiff hy) hy ω).add_const (δ+δ))
    filter_upwards [h.finite,hω,clip_eventually h hy.bounded ω,clip_eventually h hd.bounded ω]
      with k hk ht hY hD
    rw [← hY,← hD] at ht
    let f := clip (Λ k) (position ω)
    have test {P Q : Set ℂ} (hp : P ⊆ W) (hq : Disjoint Q Y)
        (hf : ∀ z ∈ P, ∀ w ∈ Q, v ≤ dist z w) :
        info (F k) (f Y) (f P) (f Q) ≤ δ := by
      have hw' : Disjoint P Y := (disjoint_sdiff_self_right.mono_right hyb).mono_left hp
      refine ht _ _ (mono _ _ (hp.trans hwd))
        (Finset.subset_sdiff.mpr ⟨sub ..,disjoint _ _ hw'⟩)
        (Finset.subset_sdiff.mpr ⟨sub ..,disjoint _ _ hq⟩) fun i hi j hj => ?_
      rw [← dist_eq_norm]
      unfold f at hi hj
      rw [mem_clip] at hi hj
      exact hf _ hi.2 _ hj.2
    have ht₁ := test (P := W \ U) (Q := Bᶜ) sdiff_subset
      (disjoint_compl_left.mono_right (hyb.trans sdiff_subset)) h₁
    have ht₂ := test hu (disjoint_union_left.mpr
      ⟨hzb.mono_right (hyb.trans sdiff_subset),disjoint_sdiff_left⟩) h₂
    have hy' := mono (Λ k) (position ω) hyb
    simp only [f,clip_sdiff,clip_union,clip_compl] at ht₁ ht₂ hy' ⊢
    exact finite hk (sub ..) (sub ..) (disjoint _ _ hzb) (mono _ _ hwb)
      hy' (mono _ _ hu) ht₁ ht₂
  rw [integral_add' hi hj,integral_const,probReal_univ,one_smul]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
