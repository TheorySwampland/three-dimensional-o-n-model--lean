module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep every intermediate stopping radius inside the same physical window. -/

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

theorem limits (hm : 1 < width m) (hr : 1 ≤ r.val) (hj : j ≤ n)
    (hi : (B:ℝ)^i*r.val ≤ (width m:ℝ)^j) :
    exp (-(log (width m)*(n:ℝ))) ≤ r.val/(width m:ℝ)^j ∧
      (B:ℝ)^i*(r.val/(width m:ℝ)^j) ≤ exp (log (width m)*(n:ℝ)) := by
  have hb : 1 < (width m:ℝ) := Nat.one_lt_cast.mpr hm
  rw [Real.exp_neg,mul_comm (log _),Real.exp_natCast_mul,Real.exp_log (by positivity)]
  constructor
  · rw [← one_div]
    exact div_le_div₀ r.property.le hr (by positivity) (pow_le_pow_right₀ hb.le hj)
  rw [← mul_div_assoc]
  exact (div_le_one_of_le₀ hi (by positivity)).trans (one_le_pow₀ hb.le)

theorem within (hw : Meet.PositiveScale l w) (hc : Depth.Common l w J)
    (s : ℕ) : ∀ᶠ n in l, actual w J n ≤ n+s := by
  filter_upwards [hc.contains hw (P := fun _ => True) (.of_forall fun _ => trivial) 1]
    with n hn
  rw [one_mul] at hn
  exact (Nat.cast_lt.mp hn).le.trans ((reach_le_index _ _).trans (Nat.le_add_right ..))

theorem all_walls (hw : Meet.PositiveScale l w) (hc : Depth.Common l w J) (hl : l ≤ atTop)
    (hm : 1 < width m) (hB : 1 ≤ B) (L s : ℕ)
    (hU : ∀ᶠ n in l, Depth.cell ν S p U (shift m L s) (log (width m)) n)
    {P : ℕ → Prop}
    (hP : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U → P i) :
    ∀ᶠ n in l, ∀ j ≤ actual w J n, ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ,
    (B:ℝ)^i*r.val ≤ (width m:ℝ)^j → P (Layout.wall (depth m L s n j) B R r i) := by
  have hℓ := Real.log_pos (Nat.one_lt_cast.mpr hm : 1 < (width m:ℝ))
  filter_upwards [within hw hc s,
    Magnetic.Word.Wall.wall_window hw hc hl hℓ hB hU hP (log (width m))]
    with n hn hv j hj r hr i hi
  obtain ⟨h₁,h₂⟩ := limits hm hr hj hi
  rw [wall m L s R r B i (hj.trans hn)]
  exact hv _ h₁ _ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
