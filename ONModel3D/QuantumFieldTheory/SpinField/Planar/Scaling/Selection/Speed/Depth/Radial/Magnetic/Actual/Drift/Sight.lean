module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Variation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A local test on an exponentially translated cube has a
single envelope in both time normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Chain.Scale.Report (layers gap)
open Residual (unitScale window_units unit_positive)
open Translate (place)
open Offset (room spread length gain)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Topology Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} {l : Filter ℕ} {a : ℕ → ℝ} {B : ℕ} {L M : ℕ → ℕ}
    {v : ℕ → Site} {f : ∀ s, Reverse.Test A (L s)}


structure Sight (l : Filter ℕ) (a : ℕ → ℝ) (B : ℕ) (L M : ℕ → ℕ)
    (v : ℕ → Site) (f : ∀ s, Reverse.Test A (L s)) : Prop where
  inside : ∀ s, τ (v s) (box (L s)) ⊆ box (M s)
  width : ∀ s, L s ≤ M s
  slow : Slow l a (fun s => (L s:ℝ))
  large : ∀ᶠ s in l, (M s:ℝ) ≤ Real.exp (B*window a s)
  size : ∀ᶠ s in l, L s ≤ room B (length a s)
  site : ∀ᶠ s in l, v s ∈ box (spread B (length a s))
  test : ∀ᶠ s in l, ∀ x, |f s x| ≤ 1

def Sight.view (h : Sight l a B L M v f) (s : ℕ) := place (h.inside s) (f s)

theorem Sight.units (h : Sight l a B L M v f) (ha : PositiveScale l a) :
    ∃ H : ℕ, ∀ᶠ s in l, L s ≤ room H (length (unitScale a) s) ∧
      v s ∈ box (spread H (length (unitScale a) s)) := by
  refine ⟨B*128,?_⟩
  filter_upwards [h.size,h.site,Offset.length_bound ha,window_units ha,
    (Offset.length_top (unit_positive ha)).eventually_ge_atTop 128] with s hs hv hl hw ht
  let n := length (unitScale a) s
  have he : length a s ≤ 128*n := by
    have hu : window (unitScale a) s ≤ (n:ℝ) := Nat.le_ceil _
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    norm_num
    linarith only [hl,hw.2,hu]
  constructor
  · refine hs.trans ?_
    rw [room,room,mul_comm B,pow_mul]
    apply Nat.pow_le_pow_left
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 128))
    rw [sq]
    nlinarith only [he,Nat.mul_le_mul_right n (show 128 ≤ n from ht)]
  exact Critical.Cut.box_subset
    (Nat.pow_le_pow_right (by decide) (by rw [mul_assoc]; exact Nat.mul_le_mul_left B he)) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
