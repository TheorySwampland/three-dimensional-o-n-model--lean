module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every exterior truncation agrees with the original source on the fixed unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Metric
open Expansion (Schedule)
open Optics (window)
variable {p : Point 2 → ℝ}

theorem holder (hp : ContDiff ℝ 1 p) :
    ∃ H ≥ (0:ℝ), ∀ (i : ℕ) {σ b : ℝ}, σ ≤ 1 → 34*b ≤ 1 →
      Cloud.Regular (window p i) 0 σ H b := by
  obtain ⟨H,hH⟩ := hp.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:Point 2) (1:ℝ)) (isCompact_closedBall ..)
  refine ⟨H,H.coe_nonneg,fun i σ b hσ hb => Expansion.weaken
    (α := 1) (b := 1/34) ?_ hσ H.coe_nonneg le_rfl (by linarith only [hb]) hb⟩
  intro y hy
  have hi : 1 ≤ (i:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hm : dist y 0 ≤ 1 := by linarith only [hy]
  have he := hH.dist_le_mul y hm 0 (mem_closedBall_self zero_le_one)
  rw [Real.dist_eq] at he
  rw [Optics.window,Optics.window,cut_one (by positivity)
    ((dist_zero_right y).symm.le.trans (hm.trans hi)),
    cut_one (by positivity) (by rw [norm_zero]; positivity),mul_one,mul_one,rpow_one]
  exact he

theorem Room.regular {F : Frame} {B r l : ℝ} {n : ℕ} {S : Schedule F.ν B}
    (h : Room F S n l r) {f : Point 2 → ℝ}
    (hh : ∀ {σ b : ℝ}, σ ≤ 1 → 34*b ≤ 1 → Cloud.Regular f 0 σ S.H b) :
    Cloud.Regular f 0 S.σ S.H (μ S.T*r) := by
  have he := h.le
  unfold δ at he
  exact hh (by linarith only [S.exponent.2,S.T.E.test.small])
    (by linarith only [h.mem.2,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
