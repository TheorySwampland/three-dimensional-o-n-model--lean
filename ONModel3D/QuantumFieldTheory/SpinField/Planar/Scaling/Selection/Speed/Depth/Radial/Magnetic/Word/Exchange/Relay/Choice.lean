module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate
import Mathlib.Tactic.Positivity

/-! Fix the decay margin first. A subsequent choice of the desired moment and the observation radius can shrink both tests and raise the precision without changing that margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate

open Real TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {a b c : ℝ}

theorem choose_small (k m : ℕ) (H : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ d > (0:ℝ), 2*d ≤ b ∧ 4*d ≤ c ∧
    ∀ (r : ℕ) (ε₀ : ℝ), 0 < ε₀ → ∀ D : ℝ, ∃ p : Rate k,
      p.decay = d ∧ p.high ≤ a ∧ p.low ≤ ε₀ ∧ 8*((r:ℝ)+1)*p.low ≤ d ∧
      H ≤ p.cap ∧ 14+2*log (width m) ≤ p.power ∧ D ≤ p.power ∧ p.cap = max 1 H := by
  obtain ⟨t,ht,hs,hc',_,hv⟩ := choose k m H ha hb hc
  refine ⟨t.decay,t.decay_pos,hs,hc',?_⟩
  intro r ε₀ hε D
  let y := min t.low (min ε₀ (t.decay/(8*((r:ℝ)+1))))
  have hy : 0 < y := lt_min t.low_pos (lt_min hε (div_pos t.decay_pos (by positivity)))
  let p : Rate k := {
    high := min t.high (y/(32*((k:ℝ)+1)))
    low := y
    decay := t.decay
    cap := max 1 H
    power := max t.power (max D (4*max 1 H+8))
    positive := lt_min t.positive (by positivity)
    gap := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    margin := (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)).trans t.margin
    small := t.small
    large := le_max_left ..
    price := (le_max_right ..).trans (le_max_right ..) }
  refine ⟨p,rfl,(min_le_left ..).trans ht,(min_le_right ..).trans (min_le_left ..),
    ?_,le_max_right ..,hv.trans (le_max_left ..),(le_max_left ..).trans (le_max_right ..),rfl⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate
end
