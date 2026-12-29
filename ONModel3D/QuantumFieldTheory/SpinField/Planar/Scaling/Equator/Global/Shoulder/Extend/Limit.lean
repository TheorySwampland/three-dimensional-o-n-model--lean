module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Outside a central rectangle the cut agrees with the horizontal
one. Both openings therefore contribute a straight-strip power bound
that tends to zero for a fixed test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

open Rim.Move
open Flat (room)

variable {S : Finset Sweep.Site → ℝ} {α K τ w L p : ℝ} {m : Form}
    {c : ℂ} {f g : ℝ → ℝ} {B X : Set ℂ}

namespace Extend

private theorem comparison (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S) (hτ : 0 < τ) (hp : p ≤ 1/8)
    (h : Frame m K τ c w L f) (hx : Test τ p c w L f X)
    (hb : Cut g B) (hh : ∀ x, |g x-c.im| ≤ L)
    (hg : ∀ z : ℂ, w + τ*L < |z.re-c.re| → (z ∈ B ↔ z.im < c.im))
    {r H : ℝ} (hr : 8*(w+τ*L) < r) (hH : r ≤ H) (hl : 2*L ≤ r) :
    fee S (box c r H) X B ≤ 2 * Rim.G S r ((1/8)*r) (2*L) := by
  let φ := fun z : ℂ => c + z
  have hf : Front.Rigid φ := ⟨c,1,fun z => by simp [φ]⟩
  have hφ : Measurable φ := measurable_const.add measurable_id
  have hi := preimage_window hf (window_box c r H)
  have hi' := preimage_window hf hx.window
  have hem := hb.measurable.preimage hφ
  have hL := h.pos
  have hu := mul_pos hτ hL
  have hwp : 0 < w := by linarith only [hu,h.width]
  have hsub : X ⊆ box c ((1/8)*r) (2*L) := by
    intro z hz
    obtain ⟨hw,hd⟩ := hx.thin z hz
    refine ⟨by linarith only [hw,hr,hu],?_⟩
    have hi := h.height z.re (by linarith only [hw,hu])
    exact (abs_sub_le z.im (f z.re) c.im).trans_lt (by
      linarith only [hd,hi,hL,mul_le_mul_of_nonneg_right hp hL.le])
  have hxy : φ ⁻¹' X ⊆ box 0 ((1/8)*r) (2*L) := by
    intro z hz
    simpa only [box,φ,mem_ofPred_eq,Complex.add_re,Complex.add_im,add_sub_cancel_left,
      Complex.zero_re,Complex.zero_im,sub_zero] using hsub hz
  have heq : fee S (φ ⁻¹' box c r H) (φ ⁻¹' X) (φ ⁻¹' B) = fee S (box c r H) X B :=
    fee_congr ht hf hi (window_box ..) hi' hx.window hem hb.measurable
      (.of_forall fun _ => Iff.rfl) (.of_forall fun _ => Iff.rfl) (.of_forall fun _ _ => Iff.rfl)
  rw [← heq]
  refine pair_bound hs he ht hi hi' hem (by linarith only [hl,hL]) hl ?_ hxy ?_
  · intro z hz
    change |(c+z).re-c.re| < r ∧ |(c+z).im-c.im| < H
    rw [Complex.add_re,Complex.add_im,add_sub_cancel_left,add_sub_cancel_left]
    exact ⟨hz.1,hz.2.trans_le hH⟩
  intro z _ hz
  change z.im < 0 ↔ c+z ∈ B
  by_cases hw : |z.re| < (1/8)*r
  · have hv : 2*L ≤ |z.im| := le_of_not_gt fun hlt =>
      hz (by simpa only [box,mem_ofPred_eq,Complex.zero_re,Complex.zero_im,sub_zero] using And.intro hw hlt)
    obtain hs|hs := le_total 0 z.im
    · rw [abs_of_nonneg hs] at hv
      refine iff_of_false hs.not_gt (fun ht' => ?_)
      have hm := hb.above _ ht'
      rw [Complex.add_im] at hm
      linarith only [hm,hv,hL,(abs_le.mp (hh (c+z).re)).2]
    rw [abs_of_nonpos hs] at hv
    exact iff_of_true (by linarith only [hv,hL]) (hb.below _ (by
      rw [Complex.add_im]
      linarith only [hv,hL,(abs_le.mp (hh (c+z).re)).1]))
  rw [hg (c+z) (by rw [Complex.add_re,add_sub_cancel_left]; linarith only [hw,hr]),
    Complex.add_im]
  constructor <;> intro hi <;> linarith only [hi]

theorem limit (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hα : 0 < α) (hg : Rim.Rate.Power (Rim.G S) (1/8) α)
    (hτ : 0 < τ) (hp : p ≤ 1/8)
    (h : Frame m K τ c w L f) (hx : Test τ p c w L f X)
    (hb : Cut g B) (hh : ∀ x, |g x-c.im| ≤ L)
    (hl : ∀ z : ℂ, w + τ*L < |z.re-c.re| → (z ∈ B ↔ z.im < c.im)) :
    Tendsto (fun n : ℕ => fee S (box c (w * 2^n) (2 * (L * 2^n))) X B) atTop (𝓝 0) := by
  have hL := h.pos
  have hW : 0 < w := (show 0 < 8*τ*L by positivity).trans_le h.width
  obtain ⟨q₀,C,hq₀,_,hG⟩ := hg
  let r (n : ℕ) := w*2^n
  have ht' : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_mul_atTop hW
  have hz := (tendsto_const_nhds (x := 2*L)).div_atTop ht'
  have hm := (((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hz).const_mul C).const_mul 2
  rw [Real.zero_rpow hα.ne',mul_zero,mul_zero] at hm
  refine squeeze_zero' (.of_forall fun _ => fee_nonneg he (window_box ..) hx.window hb.measurable) ?_ hm
  filter_upwards [ht'.eventually_gt_atTop (8*(w+τ*L)),ht'.eventually_ge_atTop (2*L),
    ht'.eventually_ge_atTop (2*L/q₀)] with n hn hn' hn''
  have hd : r n ≤ 2*(L*2^n) := by
    unfold r
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.length.trans (by linarith only [hL])) (by positivity)
  exact (comparison hs he ht hτ hp h hx hb hh hl hn hd hn').trans
    (mul_le_mul_of_nonneg_left (hG _ _ (by unfold r; positivity) (by positivity)
      ((div_le_iff₀' hq₀).mp hn'')) zero_le_two)

end Extend
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
