module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Control
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Result
import Mathlib.Tactic

/-! Transport of the radial center to the logarithmic cutoff and an inverse-width bound on the exceptional event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open scoped Topology
open FixedCenter.Large (prismMap)
open Shape (widths width_pos)
open Excess (lower)
open PhaseDiagram (torusMean)

variable {N L : ℕ+} {β ρ m δ C V d : ℝ} {r : ℕ} [NeZero r]

def cap (C : ℝ) (L : ℕ+) := C * Real.log L.val

theorem move (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1)
    (hb : Bias N β ρ m δ r) (hC : 0 < C) (V : ℝ)
    (hs : ∀ᶠ L in widths, ∀ H ∈ Set.Icc (cap C L) (L.val : ℝ),
      spread N β (prismMap (r*L.val) L.val) H ≤ (V / L.val)^2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L in widths,
      |center N β (prismMap (r*L.val) L.val) (cap C L) -
        center N β (prismMap (r*L.val) L.val) (exposure ρ m δ r L)| ≤ A / L.val := by
  obtain ⟨a,ha,hreg⟩ := regular N (half_pos hm)
  let D := Real.exp 2 * a * V^2
  have ht := (Skew.width_limit.const_div_atTop D).const_add ((m/2)^2)
  rw [add_zero] at ht
  have hgt : (m/2)^2 < m^2 := by nlinarith
  have hl := ht.eventually_lt (hb.unscaled hδ hd) hgt
  refine ⟨D+1, by unfold D; positivity, ?_⟩
  filter_upwards [hs, hl, placement r hρ hm hδ hd hC V] with L hv hL h
  obtain ⟨h1,h2,h3,-,-⟩ := h
  exact (hreg.drift ha β _ h1 h2 h3
    (fun u hu => hv u ⟨hu.1,hu.2.trans h3⟩) hL.le).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (width_pos L).le)

theorem cap_limit {A : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1)
    (hb : Bias N β ρ m δ r)
    (ha : ∀ᶠ L in widths, |center N β (prismMap (r*L.val) L.val) (cap C L) -
        center N β (prismMap (r*L.val) L.val) (exposure ρ m δ r L)| ≤ A / L.val) :
    Tendsto (fun L => radius N β (prismMap (r*L.val) L.val) (cap C L))
      widths (𝓝 m) := by
  have hc := hb.unscaled hδ hd
  have hz := Skew.width_limit.const_div_atTop A
  have hl := hc.sub hz
  have hu := hc.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have h : Tendsto (fun L => center N β (prismMap (r*L.val) L.val) (cap C L))
      widths (𝓝 (m^2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · exact ha.mono fun L hL => by linarith [(abs_le.mp hL).1]
    · exact ha.mono fun L hL => by linarith [(abs_le.mp hL).2]
  simpa only [radius, Real.sqrt_sq hm.le] using h.sqrt

theorem exceptional (r : ℕ) [NeZero r] (hN : 2 ≤ N.val) (hβ : 0 < β) (hd : 0 < d) :
    ∀ᶠ L in widths, (law N β (prismMap (r*L.val) L.val) 0).real
      {σ | d ≤ |‖torusMean σ‖ - spontaneousMagnetization N β|} ≤ 1 / L.val := by
  obtain ⟨A,b,-,hb,he⟩ := Typical.exponential hN hβ (NeZero.pos r) hd
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp
    Skew.width_limit).const_mul A
  rw [mul_zero] at ht
  filter_upwards [he,ht.eventually_lt_const zero_lt_one] with L hL hi
  rw [law_zero]
  refine (hL _ rfl).trans ((le_div_iff₀ (width_pos L)).mpr ?_)
  simp only [Function.comp_apply, Real.rpow_one] at hi
  exact le_trans (le_of_eq (by ring)) hi.le


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
