module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Frame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Cost

/-! One frame constant serves both the coincident and split remote
labels, retaining their respective costs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling Scaling.Collision Split Triple
open Fusion (Slope)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem ready (h : Magnetic ν S z μ Δ) (ρ : Slope) (H : ℝ) (hH : 1 ≤ H) :
    ∃ K : ℝ, 1 ≤ K ∧ Ready ρ ν H K := by
  obtain ⟨C,_,hc⟩ := costs h
  obtain ⟨K,hK,hf⟩ := frame h ρ (max H C) (hH.trans (le_max_left ..))
  have make {i j : ℕ} {x t : Site} {L : ℝ} (hi : i + 8 ≤ j) (hr : Record ρ ν H i)
      (hx : Remote j x) (hL : 0 < L)
      (hu : ∀ q ∈ box (4 * 2 ^ i), ∀ w ∈ box (4 * 2 ^ i),
        U ν x t q q ≤ C * L * rate ν i ∧ U ν x t q w ≤ C * L) :
      Frame ρ ν K i j x t L := by
    have hCL := mul_le_mul_of_nonneg_right (le_max_right H C) hL.le
    refine hf hi (hr.mono h.free (le_max_left ..)) hL hx ?_ ?_
    · exact fun q hq => (hu q hq q hq).1.trans
        (mul_le_mul_of_nonneg_right hCL (rate_pos h.free i).le)
    · exact fun q hq w hw => (hu q hq w hw).2.trans hCL
  refine ⟨K,hK,?_,?_⟩
  · intro i j x hi hr hx
    have hp := hc i i j hi hi x x hx hx (by rw [sub_self, norm_zero]; positivity)
    exact make hi hr hx (single_pos h.free i j) fun q hq w hw =>
      ⟨(hp q hq w hw).1, (hp q hq w hw).2.1⟩
  · intro i k j x t hi hk hr hx ht hd
    exact make hi hr hx (cost_pos h.free i k j) fun q hq w hw =>
      (hc i k j hi hk x t hx ht hd q hq w hw).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
