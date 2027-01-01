module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spatial panel eventually pays every fixed inverse power of
the trial parameter, including all translation primitives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Actual.Update (average)
open Actual.Update.Power (update)
open Actual.Update.Clip (order length)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (input span)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp)
variable {i : ℕ}

omit [Nonempty A] in
theorem Setting.price (h : Setting ν δ hc β l y q S) (C : ℝ) (j : ℕ) :
    ∀ᶠ s in l, C/(1+(S s:ℝ)) ≤ y s^j := by
  filter_upwards [h.positive.pos,h.panel ((j+1:ℕ):ℝ) (by positivity),
    absorb_nat h.positive (Nat.lt_succ_self j) |C|] with s hp hs he
  rw [Real.rpow_neg hp.le,Real.rpow_natCast] at hs
  refine (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
  rw [div_eq_mul_inv]
  have hi := inv_anti₀ (inv_pos.mpr (pow_pos hp (j+1))) (hs.trans (le_add_of_nonneg_left zero_le_one))
  rw [inv_inv] at hi
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans he

omit [Nonempty A] in
theorem Setting.top (h : Setting ν δ hc β l y q S) : Tendsto S l atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h.price (n+1) 1,h.positive.zero.eventually_le_const one_pos] with s hs hy
  rw [pow_one] at hs
  have he := (div_le_iff₀ (by positivity : 0 < 1+(S s:ℝ))).mp (hs.trans hy)
  exact (Nat.cast_le (α := ℝ)).mp (by linarith only [he])

omit [Nonempty A] in
theorem Setting.expensive (h : Setting ν δ hc β l y q S) (hd : 0 < d) (u i : ℕ) :
    ∀ᶠ s in l, y s^(-(u:ℝ)) ≤ exp (d*Update.Ring.start i (S s)) := by
  let C := 2*(span i:ℝ)
  have hC : 0 < C := by have := Update.Ring.span_pos i; unfold C; positivity
  have hu : -((u+1:ℕ):ℝ) < -(u:ℝ) := by push_cast; linarith only
  filter_upwards [h.top.eventually_ge_atTop (span i),absorb h.positive hu (C/d),
    h.panel ((u+1:ℕ):ℝ) (by positivity)] with s hs he hp
  have hr := (he.trans hp).trans (Update.Ring.start_le hs)
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hr
  apply le_trans _ (Real.add_one_le_exp _)
  exact le_add_of_le_of_nonneg ((mul_le_mul_iff_right₀ hC).mp
    (hr.trans_eq (by unfold C; ring))) zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
