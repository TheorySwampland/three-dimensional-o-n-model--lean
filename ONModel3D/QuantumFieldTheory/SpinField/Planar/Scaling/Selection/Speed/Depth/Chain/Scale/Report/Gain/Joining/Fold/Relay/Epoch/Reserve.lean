module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay the entire scale ratio from the spare physical depth, uniformly over all admissible arm lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

variable {m L s j n i B : ℕ} {R r : Spacing}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {U : Set (FieldLaw 2)}

theorem free (hw : Meet.PositiveScale l w) (hc : Depth.Common l w J)
    (hl : l ≤ atTop) (s a : ℕ) :
    ∀ᶠ n in l, ∀ j ≤ actual w J n, a+j ≤ Depth.move (-(j:ℤ)) (n+s) := by
  filter_upwards [hc.contains hw (P := fun _ => True) (.of_forall fun _ => trivial) 4,
    (eventually_ge_atTop (2*a)).filter_mono hl] with n hn ha j hj
  have h : 4 * actual w J n ≤ n := by
    have ht := hn.trans_le (Nat.cast_le.mpr (reach_le_index _ _))
    exact_mod_cast ht.le
  unfold Depth.move
  omega

theorem reserve (hw : Meet.PositiveScale l w) (hc : Depth.Common l w J)
    (hl : l ≤ atTop) (hm : 1 < width m) (R : Spacing) (L s L₀ : ℕ) :
    ∀ᶠ n in l, ∀ j ≤ actual w J n,
      L₀ ≤ depth m L s n j ∧ (width m:ℝ)^j ≤ R.val*width (depth m L s n j) := by
  have hb : 1 < (width m:ℝ) := Nat.one_lt_cast.mpr hm
  obtain ⟨a,ha⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop
    (max (width L₀:ℝ) R.val⁻¹)).exists
  filter_upwards [free hw hc hl s a] with n hn j hj
  have he : max (width L₀:ℝ) R.val⁻¹ * (width m:ℝ)^j ≤ width (depth m L s n j) := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (width m:ℝ)^j)).trans ?_
    rw [← pow_add,depth,Chain.Scale.width_radius,Nat.cast_mul,Nat.cast_pow]
    exact (pow_le_pow_right₀ hb.le (hn j hj)).trans (le_mul_of_one_le_left
      (by positivity) (Nat.one_le_cast.mpr (width_pos L)))
  constructor
  · have h : width L₀ ≤ width (depth m L s n j) :=
      Nat.cast_le (α := ℝ) |>.mp (((le_max_left ..).trans
        (le_mul_of_one_le_right (le_max_of_le_left (Nat.cast_nonneg _))
          (one_le_pow₀ hb.le))).trans he)
    unfold width at h
    omega
  rw [← inv_mul_le_iff₀ R.property]
  exact (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
