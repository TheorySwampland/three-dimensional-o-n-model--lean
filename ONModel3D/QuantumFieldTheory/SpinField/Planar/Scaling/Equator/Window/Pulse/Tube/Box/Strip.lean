module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle
import Mathlib.Tactic.Linarith

/-! Average only after the fixed-frame limit. Neither an exterior
entropy of an infinite region nor uniform box thresholds over the
observation frames are required. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Filter MeasureTheory

variable {S : Finset Site → ℝ} {U : ℕ → Finset Site}
  {R : ℕ → Finset Site → Finset Site → ℝ} {C d₀ : ℝ}

theorem separated (h : Box S U R) (hd : 0 < d₀) (ha : ∀ᵐ ω ∂law, Bound U R ω C d₀) :
    SeparatedStrips S C d₀ := by
  intro D w L hw hD hL
  have hw' := hd.trans_le hw
  have hD' := hw'.trans_le hD
  have hL' := hD'.trans_le hL
  have ht := window_band (-D) 0 L
  have hb := window_band w (w + D) L
  obtain ⟨hi, he⟩ := sampleInfo_average h.empty ht hb
  rw [stripMI, ← he]
  refine (integral_mono_ae hi (integrable_const (C * (1 + L / w))) ?_).trans_eq (by simp)
  filter_upwards [ha] with ω a
  let P := sites ω (band (-D) 0 L)
  let Q := sites ω (band w (w + D) L)
  have hp (i : Site) (hi : i ∈ P) : InRectangle 0 (-D) L D (position ω i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_sites ht.bounded).mp hi
    exact ⟨h₃.le, by linarith only [h₄], h₁.le, by linarith only [h₂]⟩
  have hq (i : Site) (hi : i ∈ Q) : Outside 0 (-D) L D w (position ω i) :=
    Or.inr (Or.inr (Or.inr (by linarith only [((mem_sites hb.bounded).mp hi).1])))
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun _ ht' hb' =>
    lt_asymm ((mem_sites ht.bounded).mp ht').2.1
      (hw'.trans ((mem_sites hb.bounded).mp hb').1)
  have hu := a.pair h hL'.le hD'.le (hL'.trans_le (le_max_left _ _)) hw' hw hdis hp hq
  rw [max_eq_left hL] at hu
  exact hu

theorem buffered (h : Box S U R) (hC : 0 ≤ C) (hd : 0 < d₀)
    (ha : ∀ᵐ ω ∂law, Bound U R ω C d₀) : BufferedExterior S C d₀ := by
  intro D w L hD hw hl hwL
  have hd' := hd.trans_le hD
  have hi := window_innerBand hd'.le w L
  have ho := window_band (-D) (w + D) L
  have hs := (innerBand_subset hd'.le w L).trans (gap_in_band hd'.le w L)
  have h₁ := integrable_sites S hi
  have h₂ := integrable_sites S ho
  have h₃ := integrable_sites S (ho.sdiff hi)
  have h₁₂ : Integrable (fun ω => S (sites ω (innerBand D w L)) +
      S (sites ω (band (-D) (w + D) L))) law := h₁.add h₂
  unfold exteriorCost Sweep.average
  rw [← integral_add h₁ h₂, ← integral_sub h₁₂ h₃]
  refine (integral_mono_ae (h₁₂.sub h₃) (integrable_const (C * (1 + L / D))) ?_).trans_eq
    (by simp)
  filter_upwards [ha] with ω a
  have hmax : max (L - 2 * D) w ≤ L :=
    max_le (sub_le_self L (mul_nonneg two_pos.le hd'.le)) hwL
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hmax hd'.le)) hC)
  rw [Pi.sub_apply, sites_sdiff ho.bounded hi.bounded]
  refine a.buffer h (x := D) (y := 0) (sub_nonneg.mpr hl) hw.le
    (hw.trans_le (le_max_right _ _)) hd' hD (sites_mono ho.bounded hs ω) ?_ ?_
  · intro i hmem
    obtain ⟨hu, hv, hx, hy⟩ := (mem_sites hi.bounded).mp hmem
    exact ⟨hx.le, by linarith only [hy], hu.le, by linarith only [hv]⟩
  · intro i hmem
    by_contra hn
    simp only [Outside, not_or, not_le] at hn
    obtain ⟨h₄, h₅, h₆, h₇⟩ := hn
    exact hmem ((mem_sites ho.bounded).mpr
      ⟨by linarith only [h₆], by linarith only [h₇],
        by linarith only [h₄], by linarith only [h₅]⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box
