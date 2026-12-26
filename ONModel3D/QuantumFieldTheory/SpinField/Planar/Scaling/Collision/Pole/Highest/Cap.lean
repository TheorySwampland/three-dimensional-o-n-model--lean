module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Ranked.Basic

/-! Both possible repeated positive labels can be separated by a
coordinate wall from the local and remote negative labels. The remote
point has fixed first coordinate, so no restriction on its radius is
needed for the vanishing statement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {d : ℕ}

private theorem ends_wall {v : Point 2} (hv : 0 < v 0 ∧ v 0 < 1/4) (R : ℝ) (i : Bool) :
    ∃ w : Ring.Wall, w.gap (ends i) < 0 ∧ 0 < w.gap v ∧ 0 < w.gap (remote R) := by
  cases i
  · refine ⟨⟨0, 3/4, false⟩, ?_, ?_, ?_⟩ <;>
      simp [Ring.Wall.gap, ends, tip_apply, remote_zero] <;> linarith only [hv.2]
  · refine ⟨⟨0, v 0 / 2, true⟩, ?_, ?_, ?_⟩ <;>
      simp [Ring.Wall.gap, ends, remote_zero] <;> linarith only [hv.1, hv.2]

theorem high_zero (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b d) (i : Bool) :
    ∀ᶠ a in cone, high ν z Δ a (replicate (d+1) i) (false :: replicate d true) = 0 := by
  filter_upwards [cone_coord] with a ha
  obtain ⟨w, hw, hv, hr⟩ := ends_wall ha a.2 i
  have hy : ∀ u ∈ [] ++ (a.1 :: replicate d (remote a.2)), 0 < w.gap u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv
    · rwa [List.eq_of_mem_replicate hu]
  have hz := Cloud.joint_cap h hg hb (hd.zero (d+1) (Nat.lt_succ_self _)) hw hy (by simp)
  rw [List.append_nil] at hz
  rw [high, ranked_local _ _ _ _ _ _ _ _ _ _ Bool.false_ne_true, List.map_replicate, hz,
    mul_zero, zero_div, Complex.ofReal_zero]

theorem high_two (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (a : Point 2 × ℝ) :
    Top.D (high ν z Δ a) (false :: replicate (k+1) true) true false (k+1) 2 =
      far ν z Δ k a.1 a.2 := by
  rw [Top.D, high, ranked_local _ _ _ _ _ _ _ _ _ _ Bool.false_ne_true,
    Complex.ofReal_re, show k+1+1-2 = k by omega, List.map_append, List.map_replicate,
    List.map_replicate]
  change (powerKernel Δ 0 a.1)⁻¹ *
    Cloud.joint ν z ([0, 0] ++ replicate k tip) ([a.1] ++ replicate (k+1) (remote a.2)) /
      Ring.factor Δ a.2 ^ (k+1) = _
  rw [far, inv_mul_eq_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
