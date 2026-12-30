module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Splits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
import Mathlib.Tactic.Linarith

/-! Cutting to the local window leaves the same number of known
rectangles. The price of a single split is uniform in the mass window.
Pass to the free state only after obtaining this bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Equator.Prior.Sheet (Thin window window_core window_neighbors window_subset cube_mono)
open Equator.Window
open Equator.Window.Ramp (Panel truth sites Ready ball)
open Equator.Window.Ramp.Budget.Geometry (ends rectangle)
open Detect (Row)
open Detect.Window.Ramp.Shell (Origin)

variable {m r n : ℕ} {c : Site} {J P Q : Finset Site}

private theorem thin {K : Finset (Site × Site)} (hk : K.card ≤ m) (c : Site) (r : ℕ) :
    Thin (K.biUnion rect ∩ window c r) (450*m) := by
  classical
  let E := K.image fun e => Equator.Prior.Sheet.crop e (ends c (7*r))
  have he : K.biUnion rect ∩ window c r = E.biUnion rect := by
    unfold E
    rw [image_biUnion,biUnion_inter]
    refine biUnion_congr rfl fun e _ => ?_
    rw [Equator.Prior.Sheet.crop_eq,rectangle]
    rfl
  rw [he]
  exact (Thin.rectangles E).mono (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_image_le.trans hk)) (by norm_num))

private theorem finite (htw : Current.BoundedTwist) (o : Origin) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ 1 →
    ∀ {n : ℕ} {c : Site} {J P Q : Finset Site}, move c (box (20*r)) ⊆ box n →
    J ⊆ box n → Thin (J ∩ window c r) (450*m) → P ⊆ move c (box r) →
    Q ⊆ box n → Disjoint Q (move c (box (2*r))) → Equator.Prior.cmi (sample β n) J P Q ≤ A := by
  obtain ⟨Z,hZ⟩ := available htw o (450*m) (by positivity)
  let x := max o.d.H Z
  have hx : o.d.H ≤ x := le_max_left ..
  have hx₁ : 1 ≤ x := by linarith [o.d.two]
  let A := o.d.C * (2*x) + o.d.limit x
  refine ⟨|A|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ⌈(2*x)^(4*o.d.p)⌉₊,eventually_gt_atTop 0] with r hr hr₀
  intro β hm n c J P Q hΛ hj ht hp hq hd
  let hμ := Row.of_band β
  have hs := hZ β (XY.freeState β) hμ XY.aligned hm hr₀ hΛ inter_subset_right ht
  have hw := window_neighbors hr₀ hΛ
  let V := move c (box (2*r))
  have hv : neighborhood V ⊆ window c r :=
    (Ramp.neighbor_ball c (2*r)).trans (cube_mono (by omega))
  have hw' : neighborhood (ball c r 2) ⊆ window c r := by rw [ball_two]; exact hv
  have hu : move c (box r) ⊆ V := cube_mono (by omega)
  let X := boxSum (XY.freeState β) r
  have he : sites (truth (J ∩ window c r)) ⊆ window c r := by
    rw [Ramp.sites_truth]; exact inter_subset_right
  have hν : LayerBridge.Surface.InRegion β (window c r) (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region _ hw
  have h₁ := (Detect.Window.Ramp.Shell.Auxiliary.Splits.start hs.splits
    (μ := XY.freeState β) hν hw' he (base o β) (hμ.boxSum_pos r) hr₀ le_rfl le_rfl
    (full c r) sdiff_subset hx (le_max_right ..) (by rw [full_width]; simpa using hx₁)
    (Nat.ceil_le.mp hr)).2
  refine (reduce β hv (window_subset hΛ) hj (hp.trans hu) hq hd).trans ?_
  rw [local_cmi β hw X inter_subset_right (hp.trans (hu.trans window_core)) sdiff_subset]
  have h₂ := Detect.Window.Ramp.Shell.submodular (hν _ (Subset.refl _)).window X
  have h₃ : Disjoint (move c (box r)) (window c r \ V) := disjoint_sdiff.mono_left hu
  exact (h₂.cmi_mono (image_mono Sum.inl hp) (Subset.refl _) (Ramp.truth_disjoint h₃)).trans
    (h₁.trans ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)))

theorem bound (ht : Current.BoundedTwist) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band,
      (r:ℝ) * Thermal.m β ≤ 1 → Bound β r m A := by
  obtain ⟨o⟩ := Origin.choose ht
  obtain ⟨A,hA,h⟩ := finite ht o m
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with r hr
  intro β hm c K hk P Q hp hd _ _
  refine le_of_tendsto (Guard.cmi_limit β _ _ _) ?_
  filter_upwards [eventually_subset_box (move c (box (20*r))),eventually_subset_box (K.biUnion rect),
    eventually_subset_box Q] with n hΛ hj hq
  exact hr β hm hΛ hj (thin hk _ _) hp hq hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect
end
