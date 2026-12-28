module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The charge on the next uniformly chosen block, after any history
which leaves the remaining positions unread. Each level includes the
probability of its first failure and its actual squared trial strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site} {c : Site}

/-- Charge attached to a trial at the first failed level. -/
def weight (i : ℕ) :=
  exitMass t.α (step t.J) (Q ν t.r N) (D ν t.r N) N i *
    trialWeight ν t.r N t.α (step t.J) (t.height i)^2

def pending (S : Finset ↥(t.B U)) (x : Site) (ω : t.Ω U) :=
  ∑ i ∈ range t.f, t.weight i *
    ((∑ b ∈ S, windowMass (location t.r ω b) (t.length i) x) / (S.card:ℝ))

theorem weight_nonneg {i : ℕ} (hi : i < t.f) : 0 ≤ t.weight i :=
  mul_nonneg (t.stop.exit_pos t.resolution.large hi).le (sq_nonneg _)

theorem moment_nonneg : 0 ≤ moment ν t.r N t.α (step t.J) t.f :=
  sum_nonneg fun _ hi => t.weight_nonneg (mem_range.mp hi)

theorem block_cube (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) :
    ((t.B U).card:ℝ) ≤ N^3 := by
  have hd := t.size.upper
  refine (t.size.candidates hu).trans ?_
  have he : N^t.δ ≤ N^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hd])
  rw [pow_succ' N 2]
  exact mul_le_mul hn he (Real.rpow_nonneg t.size.base.le _) t.size.base.le

theorem pending_le {S : Finset ↥(t.B U)} {H : t.Ω U → ℝ}
    (hh : Unseen t.k S H) (hp : ∀ ω, 0 ≤ H ω) (x : Site) :
    (∫ ω, H ω * t.pending S x ω ∂(t.law U).toMeasure) ≤
      (∫ ω, H ω ∂(t.law U).toMeasure) *
        (512000 * N^t.δ / ((S.card:ℝ) * R^3) * moment ν t.r N t.α (step t.J) t.f) := by
  change _ ≤ _ * (_ * ∑ i ∈ range t.f, t.weight i)
  simp_rw [pending,mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hw := coverage_unseen t.size (t.radii hi').1 hh hp x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw (t.weight_nonneg hi')).trans_eq ?_)
  · rw [← integral_const_mul]
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω => mul_left_comm _ _ _))
  · change t.weight i * ((∫ ω, H ω ∂(t.law U).toMeasure) *
      (512000 * N^t.δ / ((S.card:ℝ) * R^3))) = _
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
