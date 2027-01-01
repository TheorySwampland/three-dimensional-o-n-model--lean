module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Compose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Verify the physical range of the chosen sampling multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}

open Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def low (B : ℕ) := ⌈B / log 2⌉₊

theorem height {C : ℕ} (ha : PositiveScale l a) (hb : 2 ≤ b) (hc : low B ≤ C) :
    ∀ᶠ s in l, exp (B*window a s) ≤ ((b^(C*length a s):ℕ):ℝ) ∧
      ((b^(C*length a s):ℕ):ℝ) ≤ exp (((B+2*b*C:ℕ):ℝ)*window a s) := by
  have ht : (B:ℝ) / log 2 ≤ C := (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  have hu := (div_le_iff₀ (show 0 < log 2 from log_pos (by norm_num))).mp ht
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  filter_upwards [ha.large,Offset.length_bound ha] with s hs hl
  constructor
  · rw [Nat.cast_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hb' _)
    rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_natCast_mul,Nat.cast_mul,exp_le_exp]
    have he := mul_le_mul hu (Nat.le_ceil (window a s)) (zero_le_one.trans hs)
      ((Nat.cast_nonneg _).trans hu)
    unfold Offset.length
    linarith only [he]
  have he := le_limit.mp (multiple b (le_refl (C*length a s)))
  refine he.trans (exp_le_exp.mpr ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl
    (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg C)),
    mul_nonneg (Nat.cast_nonneg B) (zero_le_one.trans hs)]

theorem site {e : Site} (he : ‖e‖ ≤ 1) {j p : ℕ} (hj : j ≤ p) :
    j • e ∈ box p := by
  rw [Critical.mem_box_norm]
  exact norm_nsmul_le.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) he).trans
    (Nat.cast_le.mpr hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
