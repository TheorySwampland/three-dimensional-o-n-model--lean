module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Sample
import Mathlib.Tactic.Positivity

/-! Uniformity on a shrinking ball and the logarithmic positions is obtained at a fixed order, after the accuracy threshold has been selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

open Meet.Trajectory (Position)
open Selection.Path.Move (window_bound)
open Actual.Overlap.Interpolation (uniform)
open Actual.Residual (unit_positive)

theorem select_ball {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ → ℝ} (hr : ∀ᶠ s in l, 0 < r s) {P : ℕ → X → Prop}
    (h : ∀ x : ℕ → X, (∀ᶠ s in l, ‖x s‖ ≤ r s) → ∀ᶠ s in l, P s (x s)) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ r s → P s x := by
  have hu : ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → P s (r s • x) := by
    refine uniform (P := fun s x => P s (r s • x)) fun x hx => h (fun s => r s • x s) ?_
    filter_upwards [hr,hx] with s hr hx
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  filter_upwards [hr,hu] with s hr hu z hz
  have hb : ‖(r s)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
    exact hz
  simpa only [smul_inv_smul₀ hr.ne'] using hu _ hb

theorem select_position {a : ℕ → ℝ} (hw : PositiveScale l w)
    (ha : PositiveScale l a) (h : a =O[l] w) (i : Position l w) :
    ∃ j : Position l a, j.val = i.val := by
  obtain ⟨B,hB,hb⟩ := i.size
  obtain ⟨L,hL,hh⟩ := (window_bound hw ha h).exists_pos
  refine ⟨⟨i.val,B*L,mul_nonneg hB hL.le,?_⟩,rfl⟩
  filter_upwards [hb,hw.large,ha.large,hh.bound] with s hi hs ht hh
  rw [Real.norm_of_nonneg (zero_le_one.trans hs),Real.norm_of_nonneg (zero_le_one.trans ht)] at hh
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left hh hB)

theorem radius_pos (hw : PositiveScale l w) : ∀ᶠ s in l, 0 < radius w s :=
  (unit_positive hw).pos.mono fun _ hs => pow_pos hs 16

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
