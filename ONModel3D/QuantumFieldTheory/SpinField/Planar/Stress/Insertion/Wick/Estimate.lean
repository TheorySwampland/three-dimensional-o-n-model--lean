module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Profile

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

/-! Pointwise bounds with an ordered product of magnetic singularities.
All widths, vectors, colors, and separated positions are quantified after
the constant and the relative width threshold have been fixed. -/

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}


/-- At any admissible scale, the width enters only through a four-point
factor. The estimate also applies before the point-splitting limit has
been constructed. -/
theorem split_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (B : ℝ) (A : Tensor)
    (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (hε' : r * ε < 1)
    (x : Point 2) (l : Fin n → Fin 2) (y : Config 2 n)
    (hy : Function.Injective y) (hd : ∀ i, 2 ≤ r * radius (y i - x)) :
    |splitStress G Δ B ε A x (.inl ∘ l) y| ≤
      Real.sqrt (profile G Δ B A A ((r * ε)^2)) * count n * r^3 * orderedWeight Δ x y := by
  have hd' := exterior hr hd
  have hq := Shear.profile_nonneg hc A B (mul_pos hr hε) hε'
  have hh := split_sq_le hc (mul_pos hr hε) hε' A B l
    (magnify_injective hr (p := (x,y)) hy) hd'
  have hn := majorant_le hν hS h hG hr x l y hy hd
  have hn' := mul_le_mul_of_nonneg_left hn hq
  have h₀ := orderedWeight_nonneg Δ x y
  have hc' := count_pos n

  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs, normalized_split hc hr hε hε' A B l (x,y) hy hd', scale_eq hr,
    mul_pow, mul_pow]
  calc
    _ ≤ ((r ^ 3) ^ 2 * ((r ^ Δ) ^ n) ^ 2) *
        (profile G Δ B A A ((r * ε) ^ 2) * majorant G Δ l (magnify r (x,y))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (r ^ 3) ^ 2 *
        (profile G Δ B A A ((r * ε) ^ 2) * (((r ^ Δ) ^ n) ^ 2 *
          majorant G Δ l (magnify r (x,y)))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn' (sq_nonneg (r ^ 3))).trans_eq (by
      conv_rhs => rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq]
      ring)

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
