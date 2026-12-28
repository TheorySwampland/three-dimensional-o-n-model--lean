module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticNorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Uniform

/-! Uniform radius estimates for the split stress and the difference of
two widths. The majorant is a product in the magnetic locations alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

open Radial

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}
  {x : Point 2} {y : Config 2 n} {a : Fin n} {e : Equiv.Perm (Fin n)}

private theorem scaled_bound {F Z c R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hz : 0 ≤ Z) (h : F ^ 2 ≤ c * Z)
    (hm : ((r ^ Δ) ^ n) ^ 2 * Z ≤ D ^ 2) :
    |R * (r ^ Δ)^n * F| ≤ Real.sqrt |c| * R * D := by
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg c)]
  have he := h.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hz)
  calc
    _ ≤ R ^ 2 * ((r ^ Δ)^n)^2 * (|c| * Z) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = |c| * R^2 * (((r ^ Δ)^n)^2 * Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

private theorem majorant_nonneg (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    0 ≤ majorant G Δ l y := by
  rw [majorant_eq G Δ l hy hd]
  exact mul_nonneg (sq_nonneg _) (self_nonneg hg _)

theorem split_magnetic_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hr : 1 ≤ r)
    {t : ℝ} (ht : 0 < t) (ht' : r*t < 1) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) (A : Tensor) (B : ℝ) :
    |splitStress G Δ B t A x (.inl ∘ l) y| ≤
      Real.sqrt |profile G Δ B A A ((r*t)^2)| * r^3 *
        (magneticCount Δ n * magneticWeight Δ e y) := by
  have hr' := zero_lt_one.trans_le hr
  have hD := mul_nonneg (magneticCount_pos Δ n).le (magneticWeight_nonneg Δ e y)
  by_cases ho : n % 2 = 1
  · rw [split_zero_of_odd hν hS h hG hg ho hr' ht ht' l hy hd, abs_zero]
    positivity
  have hv := exterior hr' hd
  have hi := magnify_injective hr' (p := (x,y)) hy
  rw [normalized_split hg hr' ht ht' A B l (x,y) hy hv, scale_eq hr']
  exact scaled_bound (by positivity) hD (majorant_nonneg hg l hi hv)
    (split_sq_le hg (mul_pos hr' ht) ht' A B l hi hv)
    (magnetic_majorant hν hS h hG (by omega) hr l ha he hy hd)

theorem split_magnetic_sub_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hr : 1 ≤ r)
    {t u : ℝ} (ht : 0 < t) (ht' : r*t < 1)
    (hu : 0 < u) (hu' : r*u < 1) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) (A : Tensor) (B : ℝ) :
    |splitStress G Δ B t A x (.inl ∘ l) y - splitStress G Δ B u A x (.inl ∘ l) y| ≤
      Real.sqrt |difference G Δ B A (r*t) (r*u)| * r^3 *
        (magneticCount Δ n * magneticWeight Δ e y) := by
  have hr' := zero_lt_one.trans_le hr
  have hD := mul_nonneg (magneticCount_pos Δ n).le (magneticWeight_nonneg Δ e y)
  by_cases ho : n % 2 = 1
  · rw [split_zero_of_odd hν hS h hG hg ho hr' ht ht' l hy hd,
      split_zero_of_odd hν hS h hG hg ho hr' hu hu' l hy hd, sub_zero, abs_zero]
    positivity
  have hv := exterior hr' hd
  have hi := magnify_injective hr' (p := (x,y)) hy
  rw [normalized_split hg hr' ht ht' A B l (x,y) hy hv,
    normalized_split hg hr' hu hu' A B l (x,y) hy hv, ← mul_sub, scale_eq hr']
  exact scaled_bound (by positivity) hD (majorant_nonneg hg l hi hv)
    (split_sub_sq_le hg (mul_pos hr' ht) ht' (mul_pos hr' hu) hu' A B l hi hv)
    (magnetic_majorant hν hS h hG (by omega) hr l ha he hy hd)

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
