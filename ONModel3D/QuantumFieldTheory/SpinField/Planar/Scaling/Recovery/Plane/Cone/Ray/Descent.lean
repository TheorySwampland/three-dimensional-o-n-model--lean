module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Reach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An additive continuous reading which vanishes at sufficiently distant
translates vanishes at the original reading. The increments may depend on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : Filter ℕ} {l : ℕ → ℕ}
    {T : (ℕ → ℕ) → E →L[ℂ] E}
    {x : E} {f : E → ℂ} {K B : ℝ}

variable (hl : Tendsto l u atTop)
    (hT : ∀ p, ‖T p‖ ≤ 1)
    (hmul : ∀ (k p : ℕ → ℕ) (a : ℕ), T (a • k+p) = (T k)^a * T p)
    (hs : ∀ m : ℕ, 0 < m → ∀ p : ℕ → ℕ,
      ‖((1 - T (stride m l))^m) (T p x)‖ ≤ (1/8:ℝ)^m * B)
    (hk : 0 ≤ K) (hf : ∀ y z, f (y+z) = f y + f z) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)

include hl hT hmul hs hk hf hbound

theorem retreat {N : ℕ} (hz : ∀ p, Far u l (N+1) p → f (T p x) = 0) :
    ∀ p, Far u l N p → f (T p x) = 0 := by
  intro p hp
  have hlim : Tendsto (fun m : ℕ => (1/2:ℝ)^m * (K*B)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const (K*B)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hv (a : ℕ) (ha : m ≤ a) : f (((T (stride m l))^a) (T p x)) = 0 := by
    rw [← mul_apply_eq_comp,← hmul]
    exact hz _ (far_step hl hm hp a ha)
  refine (branch (hT _) hk hf hbound hv).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hs m hm p) hk) (by positivity : 0 ≤ (4:ℝ)^m)).trans_eq ?_
  rw [show (1/2:ℝ) = 4 * (1/8) by norm_num, mul_pow]
  ring

theorem descend (hid : T 0 = 1) (N : ℕ)
    (hz : ∀ p, Far u l N p → f (T p x) = 0) : f x = 0 := by
  induction N with
  | zero =>
    have h := hz _ (far_zero u l)
    rwa [hid,one_apply_eq_self] at h
  | succ N ih => exact ih (retreat hl hT hmul hs hk hf hbound hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
