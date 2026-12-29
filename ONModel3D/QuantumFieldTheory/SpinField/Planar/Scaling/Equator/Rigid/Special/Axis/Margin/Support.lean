module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Spatial
import Mathlib.Tactic.Linarith

/-! Compact spacetime tests inside the open axial double cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter Set
open Critical.Rotation (Plane)
open scoped ContDiff

def spacetimeWindow (f : ℝ → ℝ) (n : ℕ) (p : ℝ × Plane) : ℝ := f p.1 * spatialWindow n p.2

theorem spacetimeWindow_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (spacetimeWindow f n) :=
  (hf.comp contDiff_fst).mul ((spatialWindow_smooth n).comp contDiff_snd)

theorem spacetimeWindow_support (f : ℝ → ℝ) (n : ℕ) :
    tsupport (spacetimeWindow f n) ⊆ tsupport f ×ˢ tsupport (spatialWindow n) := by
  refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro p hp
  change f p.1 * spatialWindow n p.2 ≠ 0 at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem spacetimeWindow_compact {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (spacetimeWindow f n) :=
  (hf.prod (spatialWindow_compact n)).of_isClosed_subset (isClosed_tsupport _)
    (spacetimeWindow_support f n)

theorem spacetimeWindow_clearance {f : ℝ → ℝ} {a b : ℝ} (hf : HasCompactSupport f)
    (ht : tsupport f ⊆ Ioo (-a) b) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      tsupport (spacetimeWindow f n) ⊆ {p | ‖p.2‖ + ε < min (a + p.1) (b - p.1)} := by
  by_cases hnon : (tsupport f).Nonempty
  · let depth (s : ℝ) := min (a + s) (b - s)
    obtain ⟨s, hs, hmin⟩ := hf.exists_isMinOn hnon (f := depth) (by unfold depth; fun_prop)
    have hd : 0 < depth s := lt_min (by linarith only [(ht hs).1]) (sub_pos.mpr (ht hs).2)
    refine ⟨depth s / 2, half_pos hd, ?_⟩
    filter_upwards [spatialWindow_shrinks _ (half_pos hd)] with n hn p hp
    obtain ⟨h₁, h₂⟩ := spacetimeWindow_support f n hp
    have hp₂ : ‖p.2‖ < depth s / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hn h₂
    have hd' : depth s ≤ depth p.1 := hmin h₁
    change ‖p.2‖ + depth s / 2 < depth p.1
    linarith only [hp₂, hd']
  · refine ⟨1, one_pos, .of_forall fun n p hp => ?_⟩
    exact (hnon ⟨p.1, (spacetimeWindow_support f n hp).1⟩).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
