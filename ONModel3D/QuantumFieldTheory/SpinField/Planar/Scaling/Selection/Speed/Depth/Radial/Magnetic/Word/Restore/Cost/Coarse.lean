module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Levels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Beyond the diameter there is a single outer ball. Its integral is paid once per nonempty configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical

variable {I : Type} {z : I → Point 2} {R : I → ℝ}
    {T : Finset (ℕ × Site)} {j : ℕ} {a c u D : ℝ}

open Network.Volume (diameter)

variable [Fintype I] {b : ℕ → ℝ}

theorem coarse (hb : ∀ j, 0 < b j) (hr : ∀ j, 2*b j ≤ b (j+1))
    (hc : 1 ≤ c) (hR : ∀ i, 0 < R i)
    (hn : ∀ w ∈ T, Close z R c (b w.1) w.2)
    (hD : ∀ w ∈ T, b w.1 ≤ c * diameter z R) :
    T.card * credit c ≤ omega z R (diameter z R) +
      Fintype.card I * (8*unitVolume * Real.log (2*c^2)) := by
  refine (count hb hr (zero_lt_one.trans_le hc) hR hn hD).trans ?_
  rcases isEmpty_or_nonempty I with hi|hi
  · simp only [Network.Volume.omega_empty,Fintype.card_eq_zero,Nat.cast_zero,zero_mul,add_zero,le_refl]
  let d := diameter z R
  have hd : 0 < d :=
    (hR (Classical.arbitrary I)).trans_le (Network.Volume.size_le z R _)
  have hh : 1 ≤ 2*c^2 := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hc)
  have he : 2*(c*(c*d)) = (2*c^2)*d := by ring
  rw [he]
  have ht := Network.Flow.omega_beyond (z := z) hR (Network.Volume.distance_le z R) hd
    (le_mul_of_one_le_left hd.le hh)
  rw [mul_div_cancel_right₀ _ hd.ne'] at ht
  exact ht.trans (add_le_add le_rfl (le_mul_of_one_le_left
    (mul_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le) (Real.log_nonneg hh))
    (Nat.one_le_cast.mpr Fintype.card_pos)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
