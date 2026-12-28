module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Allowance
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Recentering a prediction on a larger wall
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Report (wall)

variable {b : ℕ} {x : Site}

theorem neg_mem (hx : x ∈ box s) : -x ∈ box s := by
  rw [mem_box_norm, norm_neg]
  exact mem_box_norm.mp hx

theorem shift_cancel (x : Site) (X : Observable) : shift (-x) (shift x X) = X := by
  funext ω
  refine congrArg X (funext fun u => ?_)
  exact congrArg ω (neg_add_cancel_left x u)

theorem outer_shift (hs : 0 < s) (hx : x ∈ box s) (hX : IsBoundedObservable X) :
    wall (2*s) (shift (-x) (wall s (shift x X))) = wall (2*s) X := by
  have hm : move (-x) (box (s-1)) ⊆ box (2*s-1) := by
    intro y hy
    have hu : y - (-x) ∈ box (s-1) := (mem_move (-x) _).mp (by simpa using hy)
    simpa only [sub_add_cancel] using Cut.box_subset (by omega : s-1+s ≤ 2*s-1)
      (add_mem hu (neg_mem hx))
  have he : shift (-x) (wall s (shift x X)) =
      gibbsAverage (move (-x) (box (s-1))) (shift (-x) (shift x X)) :=
    gibbsAverage_shift (hX.translate x).1 (-x) _
  rw [he, shift_cancel]
  exact gibbsAverage_tower hm hX

theorem wall_moment (hr : 0 < r) (hX : IsBoundedObservable X) :
    normMoment r 6 (wall r X) ≤ normMoment r 6 X := by
  have h₁ : DependsOn (fun _ : SpinConfiguration 2 => (1:ℝ)) (cubeWall r : Set Site) :=
    fun _ _ _ => rfl
  have hh := power_wall (by decide : 2 ≤ 2*6) hr hX (.of_continuous continuous_const)
    h₁ (fun _ => zero_le_one)
  simpa only [power_twice, mul_one] using! hh

theorem Costs.recenter (hC : Costs b C A) (hs : b ≤ s) (hx : x ∈ box s)
    (hX : IsBoundedObservable X) (hl : Local s (shift x X)) :
    normMoment (2*s) 6 (wall (2*s) X) ≤ C * normMoment s 6 (wall s (shift x X)) := by
  have hs' : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (hC.lower.trans hs)
  rw [← outer_shift hs' hx hX]
  refine (wall_moment (by omega) ((hl.wall hs').bounded.translate _)).trans ?_
  exact hC.moment hs le_rfl (Cut.box_subset (by omega) (neg_mem hx)) (hl.wall hs') 6

theorem level_le {a : ℝ} (ha : 0 < a) (h : level s 12 a X ≤ 1) :
    normMoment s 6 X ≤ a^6 := by
  have hh : normMoment s 6 (a⁻¹ • X) ≤ 1 := by
    change (∫ ω, power (2*6) (a⁻¹ • X) ω ∂(freeCube s).toMeasure) ≤ 1 at h
    simp_rw [power_twice] at h
    exact h
  rwa [normMoment_smul, abs_of_pos (inv_pos.mpr ha), inv_pow,
    inv_mul_le_iff₀ (pow_pos ha _), mul_one] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
