module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Smoothing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique

/-! Two-center collision coefficients at every charge. A common lattice
for each translation is sufficient, because the field limit is a full
mesh limit. The arm comparison applies to one whole group of labels,
then polarization separates the individual probability windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {b : ℕ → ℝ} {k : ℕ} {x y : Point 2}

theorem Input.collisionLaw (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ) :
    ∃ b : ℕ → ℝ, CollisionLaw μ Δ b := by
  have ht := Split.translation h (Split.travel h.toRegular)
  obtain ⟨b, hb⟩ := Split.radial h (Split.unique h hu ht Split.smoothing (Split.comparison h))
  exact ⟨b, fun k x y hxy => Split.mixed h (hb k x y hxy)⟩

theorem CollisionLaw.repeated_limit (hb : CollisionLaw μ Δ b) (k : ℕ)
    (hxy : x ≠ y) {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    Tendsto (fun j => moment μ (List.replicate k (f j)) (List.replicate k (g j)))
      atTop (𝓝 ((b k * powerKernel Δ x y ^ k : ℝ) : ℂ)) := by
  simpa only [List.ofFn_const] using hb k x y hxy (fun _ => f) (fun _ => g)
    (fun _ => hf) (fun _ => hg)

theorem CollisionLaw.real_limit (hb : CollisionLaw μ Δ b) (k : ℕ)
    (hxy : x ≠ y) {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    Tendsto (fun j => repeated μ k (f j) (g j)) atTop (𝓝 (b k * powerKernel Δ x y ^ k)) :=
  (Complex.continuous_re.tendsto _).comp (hb.repeated_limit k hxy hf hg)

theorem CollisionLaw.double (hb : CollisionLaw μ Δ b) (hz : b 2 = 0) : DoubleCollision μ := by
  intro x y hxy f g hf hg
  simpa only [hz, zero_mul, Complex.ofReal_zero, List.replicate_succ, List.replicate_zero] using hb.repeated_limit 2 hxy hf hg

theorem powerKernel_pos (Δ : ℝ) (h : x ≠ y) : 0 < powerKernel Δ x y :=
  Real.rpow_pos_of_pos (radius_pos (sub_ne_zero.mpr h)) _

namespace CollisionLaw

private theorem value (hb : CollisionLaw μ Δ b) (k : ℕ) :
    ∃ f g : ℕ → RealTest, Concentrates f 1 ∧ Concentrates g 0 ∧
      Tendsto (fun j => repeated μ k (f j) (g j)) atTop
        (𝓝 (b k * powerKernel Δ 1 0 ^ k)) :=
  ⟨_, _, Split.bump_concentrates _, Split.bump_concentrates _, hb.real_limit k one_ne_zero
    (Split.bump_concentrates _) (Split.bump_concentrates _)⟩

theorem nonneg (hb : CollisionLaw μ Δ b) (h : Input ν S z μ Δ) (k : ℕ) :
    0 ≤ b k := by
  obtain ⟨f, g, hf, hg, ht⟩ := hb.value k
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto' ht ?_)
    (pow_pos (powerKernel_pos Δ one_ne_zero) _)
  exact fun j => h.repeated_nonneg (hf.window j) (hg.window j) _

theorem zero (hb : CollisionLaw μ Δ b) : b 0 = 1 := by
  obtain ⟨f, g, _, _, ht⟩ := hb.value 0
  simp only [pow_zero, mul_one] at ht
  exact tendsto_nhds_unique ht (by simp [repeated, moment])

theorem one (hb : CollisionLaw μ Δ b) (hu : UnitCovariance μ Δ) : b 1 = 1 := by
  obtain ⟨f, g, hf, hg, ht⟩ := hb.value 1
  have he := tendsto_nhds_unique ht ((Complex.continuous_re.tendsto _).comp
    (pair_tendsto_of_concentrates hu one_ne_zero hf hg))
  rw [pow_one, Complex.ofReal_re] at he
  exact (mul_eq_right₀ (powerKernel_pos Δ one_ne_zero).ne').mp he

theorem succ_le (hb : CollisionLaw μ Δ b) (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (k : ℕ) : b (k+1) ≤ (k+1 : ℕ) * b k := by
  obtain ⟨f, g, hf, hg, ht⟩ := hb.value (k+1)
  have h₁ := (Complex.continuous_re.tendsto _).comp
    (pair_tendsto_of_concentrates hu one_ne_zero hf hg)
  have h₂ := hb.real_limit k one_ne_zero hf hg
  have he := le_of_tendsto_of_tendsto' ht
    ((h₁.mul h₂).const_mul ((k+1 : ℕ) : ℝ)) fun j =>
      h.replicate_bound (hf.window j) (hg.window j) k
  refine le_of_mul_le_mul_right (he.trans_eq ?_) (pow_pos (powerKernel_pos Δ one_ne_zero) _)
  rw [Complex.ofReal_re, pow_succ]
  ring

end CollisionLaw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
