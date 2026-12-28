module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Pickup

/-! One convergent sequence of raw dipole readings suffices. The
bounded magnetic witness and the cost at the unit wall bound that
sequence even when the lattice multiplier is unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter
open Magnify (Ready)
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ}
  {e a N T p C M : ℝ}

theorem Holds.select (h : Holds L G H A r S z e a N T) (ha : 0 < a) (hT : 0 < T)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C)
    (hH : H.Inside) (hA : A.Outside) (hS : Tendsto S atTop atTop)
    (hr : ∀ i, 1 ≤ r i) (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (hz : ∀ i, 0 < z i)
    (hb : ∀ j : ℕ, ∀ b : ℝ, ((2:ℝ)^j)^p < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    ∃ x : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (measured L G H A r S z 1 ∘ φ) atTop (𝓝 x) := by
  let U := (2*a*(T*C*2)+1)/(a/2)
  have hu : ∀ᶠ i in atTop, measured L G H A r S z 1 i ∈ Set.Icc (-U) U := by
    have hh := hb 0 2 (by simp)
    filter_upwards [hc,h 0 1 zero_lt_one, Magnify.small_radius hS hr hs 0,hh]
      with i hi hm hv hw
    have hm' := hm.lower
    simp only [measured,signal,radius,back,pow_zero,inv_one,one_mul] at hm' hv hw ⊢
    have ht := pickup_le (G := G) hi hC hH hA hv.1 hv.2 (hz i) hT
    have hl := ht.trans (mul_le_mul_of_nonneg_left hw.le (mul_pos hT hC).le)
    apply abs_le.mp
    exact (le_div_iff₀' (half_pos ha)).mpr (hm'.trans
      (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) le_rfl))
  obtain ⟨x,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  exact ⟨x,φ,hφ,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
