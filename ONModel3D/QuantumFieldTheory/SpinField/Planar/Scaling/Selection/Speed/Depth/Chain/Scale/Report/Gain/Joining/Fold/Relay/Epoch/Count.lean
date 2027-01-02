module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Turn the geometric terminal range into a single linear bound on every number of transitions. -/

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

theorem count (m : ℕ) {B : ℕ} (hB : 1 < B) :
    ∃ d : ℕ, ∀ {j n : ℕ} {r : Spacing}, 1 ≤ r.val →
      (B:ℝ)^n*r.val ≤ (width m:ℝ)^j → j+n ≤ d*j := by
  have hb : 1 < (B:ℝ) := Nat.one_lt_cast.mpr hB
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop
    (width m:ℝ)).exists
  refine ⟨1+d,?_⟩
  intro j n r hr hn
  rw [add_mul,one_mul]
  apply Nat.add_le_add_left
  apply (pow_le_pow_iff_right₀ hb).mp
  rw [pow_mul]
  exact (le_mul_of_one_le_right (by positivity) hr).trans (hn.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _))

theorem initial (hm : 1 ≤ B) (hr : 1 ≤ r.val)
    (hn : (B:ℝ)^n*r.val ≤ (width m:ℝ)^j)
    (hw : (width m:ℝ)^j ≤ R.val*width L) :
    (B:ℝ)^n ≤ R.val*width L ∧
    ∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j := by
  refine ⟨(le_mul_of_one_le_right (by positivity) hr).trans (hn.trans hw),fun i hi => ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (Nat.one_le_cast.mpr hm) hi) r.property.le).trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
