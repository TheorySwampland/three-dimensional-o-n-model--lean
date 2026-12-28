module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Strong

/-! Select a finite angular precision using squared errors of
finite-window readouts alone. The resulting calibration holds for
all sufficiently large windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

/-- The scalar depends only on the angles of the square of radius
`h + k`. Both conditional densities use the actual free state. -/
def amplitude (k : ℕ) := observable (readout S (Nat.le_add_right h k))

theorem square_error (k m : ℕ) :
    (∫ σ, (amplitude S k σ - amplitude S m σ)^2 ∂vacuum) =
      dist (stage S k) (stage S m)^2 := by
  rw [dist_eq_norm,← Cross.Plane.embed.norm_map,map_sub,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  have hv (n : ℕ) : ⇑(Cross.Plane.embed (stage S n)) =ᵐ[vacuum] amplitude S n :=
    (agrees _).trans (signal_value S _)
  filter_upwards [Lp.coeFn_sub (Cross.Plane.embed (stage S k)) (Cross.Plane.embed (stage S m)),
    hv k,hv m] with σ he hk hm
  rw [Real.inner_apply,he,Pi.sub_apply,hk,hm,sq]

def accuracy (h : ℕ) : ℝ := 1 / ((h:ℝ) + 1)

theorem accuracy_pos (h : ℕ) : 0 < accuracy h := by unfold accuracy; positivity

/-- Calibration is a comparison between finite windows only. -/
def Calibrated (k : ℕ) : Prop :=
  ∀ m ≥ k, (∫ σ, (amplitude S k σ - amplitude S m σ)^2 ∂vacuum) ≤ accuracy h ^ 2

variable (hh : 1 ≤ h)

include hh in
theorem eventually_calibrated : ∀ᶠ k in atTop, Calibrated S k := by
  have ht := (Metric.tendsto_nhds.mp (strong S hh) _ (half_pos (accuracy_pos h)))
  obtain ⟨m,hm⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop m] with k hk
  intro n hn
  rw [square_error]
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  refine (dist_triangle _ ((column S).reference hh) _).trans ?_
  rw [dist_comm _ (stage S n)]
  exact (add_le_add (hm k hk).le (hm n (hk.trans hn)).le).trans_eq (add_halves _)

theorem calibrated_distance {k : ℕ} (hk : Calibrated S k) :
    dist (stage S k) ((column S).reference hh) ≤ accuracy h := by
  refine le_of_tendsto ((tendsto_const_nhds (x := stage S k)).dist (strong S hh)) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (sq_le_sq₀ dist_nonneg (accuracy_pos h).le).mp ((square_error S k m).symm.le.trans (hk m hm))

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
