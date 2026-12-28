module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The pointwise estimate for the normalized two-side record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
open Record

variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}

private theorem normalize {p q C Z J X Y A B K : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 < C) (hz : 0 < Z)
    (h : |J * Z - X * Y| ≤ K * A * B) :
    |p * q * J / (C ^ 2 * Z) - p * X / (C * Z) * (q * Y / (C * Z))| ≤
      K * (p * A / (C * Z)) * (q * B / (C * Z)) := by
  have h₀ : 0 ≤ p * q / (C * Z) ^ 2 := by positivity
  have he : p * q * J / (C ^ 2 * Z) - p * X / (C * Z) * (q * Y / (C * Z)) =
      p * q / (C * Z) ^ 2 * (J * Z - X * Y) := by
    field_simp
  rw [he,abs_mul,abs_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left h h₀).trans_eq ?_
  ring

theorem bound (h : Pattern.Bound) (hs : Record.Ready o s) (ht : Record.Ready o t) (hd : Record.Remote o s t)
    {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ 1) (hr : Scale.Rotates s.area t.area Ω L)
    (hf : Record.Reads s F) (he : ∀ z, F (-z) = F z) (hg : Record.Reads t G) (he' : ∀ z, G (-z) = G z)
    (ω : BondState s.area) (ξ : BondState t.area) (a b : Angles Ω) :
    |both o s t F G ω ξ a b - Record.value o s F ω a * Record.value o t G ξ b| ≤
      (11 * Real.exp 11) * L * price o s F ω a * price o t G ξ b := by
  have hb := h hd.disjoint hd.separate
    (XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le Ω Ω)
    hs.nonempty ht.nonempty hl hl' (hr o)
    (Cluster.maps o hs.inside s.window ω 0) (Cluster.maps o hs.inside s.window ω 1)
    (Cluster.maps o ht.inside t.window ξ 0) (Cluster.maps o ht.inside t.window ξ 1)
    (Cluster.reads o hs.inside hs.window hs.wall ω hf a)
    (Cluster.symmetric o s.window s.wall ω he a)
    (Cluster.reads o ht.inside ht.window ht.wall ξ hg b)
    (Cluster.symmetric o t.window t.wall ξ he' b) a b
  rw [Cluster.key_card (hs.window.trans hs.inside),
      Cluster.key_card (ht.window.trans ht.inside)] at hb
  exact normalize (Cluster.inner_nonneg o ω a) (Cluster.inner_nonneg o ξ b)
    (copies_pos Ω) (total_positive o) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score
end
