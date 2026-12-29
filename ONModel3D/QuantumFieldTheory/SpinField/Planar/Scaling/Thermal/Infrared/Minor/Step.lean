module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Step

/-! Vanishing at the current dipole forces vanishing at all earlier
dyadic dipoles. At a fixed accuracy the angular constant is finite,
which suffices to erase the whole-wall predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction hiding radius
open Filter
open scoped Topology

open Mode (power radius reading signal)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ} {e a x : ℝ}

theorem Control.comp (h : Control L G H A r S z e a) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Control (L ∘ φ) G H A (r ∘ φ) (S ∘ φ) (z ∘ φ) e a := by
  intro j δ hδ
  obtain ⟨N,hN⟩ := h j δ hδ
  exact ⟨N,hφ.eventually hN⟩

theorem Control.double (h : Control L G H A r S z e a) (ha : 0 < a)
    (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 x)) :
    Tendsto (measured L G H A r S z 2) atTop (𝓝 ((2:ℝ)^(-e)*x)) := by
  rw [show (2:ℝ)^(-e)*x = (a*2^(-e))*x/a by field_simp]
  refine Mode.transfer ha (by positivity) hx ?_
  intro δ hδ
  obtain ⟨_,hb⟩ := h 0 δ hδ
  filter_upwards [hb] with i hi
  simpa only [measured,signal,radius,pow_zero,inv_one,one_mul,mul_sub,mul_assoc] using hi.step

theorem Control.inward_zero (h : Control L G H A r S z e a) (ha : 0 < a)
    (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (reading L G H A r S z j) atTop (𝓝 0) := by
  induction j with
  | zero => rwa [Mode.reading_zero]
  | succ j ih =>
    have he : 0 < a * (2:ℝ)^(-e) := by positivity
    suffices hh : Tendsto (reading L G H A r S z (j+1)) atTop
        (𝓝 (a*0 / (a*2^(-e)))) by simpa using hh
    refine Mode.transfer he ha ih ?_
    intro δ hδ
    obtain ⟨_,hb⟩ := h (j+1) δ hδ
    filter_upwards [hb] with i hi
    have hu : 2*radius (j+1) (S i) = radius j (S i) := by simpa using Mode.mul_radius j 1 (S i)
    have hs := hi.step
    rw [hu,mul_sub,← mul_assoc,abs_sub_comm] at hs
    simp only [reading]
    convert hs using 1
    congr 1
    ring

theorem Control.outer_zero (h : Control L G H A r S z e a) (ha : 0 < a)
    (hz : ∀ i, 0 < z i) (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (full L G H r S z j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun i =>
    hb.trans_le (mul_nonneg (hz i).le (fullPrediction_nonneg ..)),fun b hb => ?_⟩
  let δ := (a/2*b)/2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := h j δ hδ
  have ht := ((h.inward_zero ha hx j).abs.const_mul N).add_const δ
  rw [abs_zero,mul_zero,zero_add] at ht
  filter_upwards [hN,ht.eventually_lt_const (half_lt_self (mul_pos (half_pos ha) hb))] with i hi hu
  exact lt_of_mul_lt_mul_left (hi.outer.trans_lt hu) (half_pos ha).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
