module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Clear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform room at all cells separated from the central chart, at any fixed positive lower bound on the ratio of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

theorem margin_le (s : Resolution) (m : ℕ) :
    (margin m:ℝ) / s.width m ≤ (1/2:ℝ)^(m/2) := by
  have hw := Nat.cast_pos (α := ℝ) |>.mpr (s.width_pos m)
  rw [margin,Translation.radius,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,
    div_le_iff₀ hw,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
  have he : 2^(m/16 + m/2) ≤ s.width m := by
    have hb : 2 ≤ s.b := s.hb
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show m/16 + m/2 ≤ m by omega)).trans
      ((Nat.pow_le_pow_left hb m).trans (Nat.le_mul_of_pos_left _ s.hN))
  exact_mod_cast he

theorem room_le (s : Resolution) (m : ℕ) :
    s.room m ≤ (margin m:ℝ)/s.width m := by
  have hm : 1 ≤ (margin m:ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m/16))
  have hw : 0 < (s.width m:ℝ) := Nat.cast_pos.mpr (s.width_pos m)
  rw [Resolution.room,Spherical.Atlas.gap]
  field_simp
  linarith only [hm]

theorem clear_eventually (s : Resolution) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ d : Spacing, c * s.width m ≤ d.val → ∀ i : Fin (s.count m),
      ∀ z, ε ≤ dist (s.center m i) (embed z) → Clear s m i d z := by
  have ht : Tendsto (fun m : ℕ => m/2) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (2*j)).mono fun _ h => by omega
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp ht).const_mul (1 + 2/c)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_le_const he] with m hm d hd i z hz
  have hw : 0 < (s.width m:ℝ) := Nat.cast_pos.mpr (s.width_pos m)
  refine le_trans ?_ hz
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (margin_le s m)
    (by positivity : 0 ≤ 1 + 2/c)) hm)
  rw [add_mul,one_mul]
  refine add_le_add (room_le s m) ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_eq
    (div_mul_div_comm ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
