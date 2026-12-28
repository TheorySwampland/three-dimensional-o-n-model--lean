module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first two terms at zero curvature already determine the finite
part on the sphere. The point response includes the sphere volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source

open Filter Real Set
open scoped Topology


/-- The volume and curvature contributions to the spherical pressure. -/
def leading (ν a b t : ℝ) := a * t ^ (3 * ν) + b * t ^ ν

/-- The derivative of the remainder, read at curvature `t^(-2ν)`. -/
def remainder (M : ℝ → ℝ) (ν a b t : ℝ) :=
  t ^ (3 * ν - 1) * (M (t ^ (-2 * ν)) - (3 * ν * a + ν * b * t ^ (-2 * ν)))

variable {F M : ℝ → ℝ} {ν a b A t : ℝ}

theorem derivative (ht : 0 < t)
    (hF : HasDerivAt F (t ^ (3 * ν - 1) * M (t ^ (-2 * ν))) t) (a b : ℝ) :
    HasDerivAt (fun x => F x - leading ν a b x) (remainder M ν a b t) t := by
  have h₁ := (hasDerivAt_rpow_const (p := 3 * ν) (Or.inl ht.ne')).const_mul a
  have h₂ := (hasDerivAt_rpow_const (p := ν) (Or.inl ht.ne')).const_mul b
  refine (hF.sub (h₁.add h₂)).congr_deriv ?_
  dsimp only [remainder]
  rw [show t ^ (ν - 1) = t ^ (3 * ν - 1) * t ^ (-2 * ν) by
    rw [← rpow_add ht]
    ring_nf]
  ring

theorem derivative_bound (ht : 0 < t)
    (hb : |M (t ^ (-2 * ν)) - (3 * ν * a + ν * b * t ^ (-2 * ν))| ≤
      ν * A * (t ^ (-2 * ν)) ^ 2) :
    |remainder M ν a b t| ≤ ν * A * t ^ (-ν - 1) := by
  have hp := rpow_pos_of_pos ht (3 * ν - 1)
  rw [remainder, abs_mul, abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hb hp.le).trans_eq
  rw [sq, mul_left_comm, ← rpow_add ht, ← rpow_add ht]
  ring_nf

/-- Expansion of the spherical pressure and its logarithmic derivative
with a common coefficient for the error. The constant part is determined
by the pressure along this ray. -/
theorem sphere (hν : 0 < ν) (hA : 0 ≤ A)
    (hd : ∀ᶠ t : ℝ in atTop,
      HasDerivAt F (t ^ (3 * ν - 1) * M (t ^ (-2 * ν))) t)
    (hb : ∀ᶠ s : ℝ in 𝓝[>] 0, |M s - (3 * ν * a + ν * b * s)| ≤ ν * A * s ^ 2) :
    ∃ f : ℝ, Tendsto (fun x => F x - leading ν a b x) atTop (𝓝 f) ∧
      ∀ᶠ t in atTop, |F t - leading ν a b t - f| ≤ A * t ^ (-ν) ∧
        |t * deriv F t - (3 * ν * a * t ^ (3 * ν) + ν * b * t ^ ν)| ≤
          ν * A * t ^ (-ν) := by
  have ht : Tendsto (fun t : ℝ => t ^ (-2 * ν)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [neg_mul]
      exact tendsto_rpow_neg_atTop (mul_pos two_pos hν)
    · exact (eventually_gt_atTop 0).mono fun _ ht => rpow_pos_of_pos ht _
  obtain ⟨s, hs⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (hd.and (ht.eventually hb)))
  have he := finite_part (R := fun x => F x - leading ν a b x)
    (D := remainder M ν a b) (hs s le_rfl).1 hν hA
    (fun t h => derivative (hs t h).1 (hs t h).2.1 a b)
    (fun t h => derivative_bound (hs t h).1 (hs t h).2.2)
  obtain ⟨f, hf, hu⟩ := he
  refine ⟨f, hf, ?_⟩
  filter_upwards [eventually_ge_atTop s] with t h
  obtain ⟨h₀,hd',hb'⟩ := hs t h
  refine ⟨hu t h, ?_⟩
  have hv := mul_le_mul_of_nonneg_left (derivative_bound h₀ hb') h₀.le
  rw [← abs_of_pos h₀, ← abs_mul, abs_of_pos h₀] at hv
  rw [hd'.deriv, show t ^ ν = t ^ (3 * ν) * t ^ (-2 * ν) by
    rw [← rpow_add h₀]
    ring_nf]
  rw [remainder, rpow_sub_one h₀.ne', rpow_sub_one h₀.ne'] at hv
  rw [rpow_sub_one h₀.ne']
  field_simp at hv ⊢
  convert hv using 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source
end
