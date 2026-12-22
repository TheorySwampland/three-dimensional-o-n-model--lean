module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

/-! A comparison with the product of four standard deviations has two uses.
It excludes a zero limiting denominator and bounds the quotient on the whole
spacing filter, including meshes on which some window might vanish. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Filter
open scoped Topology

variable {ι α : Type*} {l : Filter ι} {L : Filter α} {a : ι → α}
  {u : α → ℝ} {κ d : ι → ℝ} {K D : ℝ}

theorem neg_div_le_three (hd : 0 ≤ D) (hb : -K ≤ 3 * D) : -K / D ≤ 3 := by
  rcases hd.eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  exact (div_le_iff₀ h).mpr hb

/-- The same sequence works for the ratio, without separately assuming
nondegeneracy of any of the four limiting variances. -/
theorem pos_and_tendsto_neg_div [l.NeBot] (hk : Tendsto κ l (𝓝 K)) (hd : Tendsto d l (𝓝 D))
    (hb : ∀ᶠ j in l, -κ j ≤ 3 * d j) (hK : K < 0) :
    0 < D ∧ 0 < -K / D ∧ Tendsto (fun j => -κ j / d j) l (𝓝 (-K / D)) := by
  have h : -K ≤ 3 * D := le_of_tendsto_of_tendsto hk.neg (hd.const_mul 3) hb
  have hD : 0 < D := pos_of_mul_pos_right ((neg_pos.mpr hK).trans_le h) (by positivity)
  exact ⟨hD, div_pos (neg_pos.mpr hK) hD, hk.neg.div hd hD.ne'⟩

/-- A subsequential real limit bounds the limsup from below. An eventual
upper bound along the full filter supplies boundedness, and the limit itself
supplies coboundedness for the reverse estimate. -/
theorem limsup_bounds [l.NeBot] (ha : Tendsto a l L) {r B : ℝ}
    (ht : Tendsto (fun j => u (a j)) l (𝓝 r)) (hb : ∀ᶠ t in L, u t ≤ B) :
    r ≤ limsup u L ∧ limsup u L ≤ B := by
  have h (b : ℝ) (h' : ∀ᶠ t in L, u t ≤ b) : r ≤ b :=
    le_of_tendsto ht (ha.eventually h')
  exact ⟨le_limsup_of_le ⟨B, hb⟩ h, limsup_le_of_le ⟨r, h⟩ hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
