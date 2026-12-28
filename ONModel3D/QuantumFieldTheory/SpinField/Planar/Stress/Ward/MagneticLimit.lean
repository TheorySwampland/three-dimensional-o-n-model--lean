module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticBound

/-! Uniform approximation after normalizing the stress by the cube of
the shell radius. The fixed magnetic product is independent of the radius. -/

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

def profileError (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor) (s : ℝ) : ℝ :=
  Real.sqrt |profile G Δ B A A (s^2) - profileLimit G Δ B A A|

theorem profileError_tendsto (hp : HasPointSplitting G Δ B)
    {A : Tensor} (hA : A.IsSymm) :
    Tendsto (profileError G Δ B A) (𝓝[>] 0) (𝓝 0) := by
  have ht := (profile_tendsto hp hA A).comp (tendsto_width_square one_pos)
  unfold profileError
  simpa only [Function.comp_def, one_mul, sub_self, abs_zero, Real.sqrt_zero]
    using (ht.sub_const (profileLimit G Δ B A A)).abs.sqrt

private theorem difference_limit (hp : HasPointSplitting G Δ B)
    {A : Tensor} (hA : A.IsSymm) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun u => Real.sqrt |difference G Δ B A (r*t) (r*u)|)
      (𝓝[>] 0) (𝓝 (profileError G Δ B A (r*t))) := by
  have h₁ := (profile_tendsto hp hA A).comp (tendsto_width_square hr)
  have h₂ := (profile_tendsto hp hA A).comp ((tendsto_width (mul_pos hr ht)).comp
    (tendsto_width hr))
  have h := ((h₁.const_add (profile G Δ B A A ((r*t)^2))).sub (h₂.const_mul 2)).abs.sqrt
  simp only [Function.comp_def, mul_comm (r*t), show ∀ a b : ℝ, a+b-2*b = a-b from by
    intros; ring] at h
  exact h

theorem exterior_cons (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) : Function.Injective (Fin.cons x y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, hy⟩
  rintro ⟨i,rfl⟩
  have h := hd i
  norm_num [radius] at h

theorem magnetic_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hr : 1 ≤ r) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) {A : Tensor} (hA : A.IsSymm) :
    |G (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)| ≤
      Real.sqrt |profileLimit G Δ B A A| * r^3 *
        (magneticCount Δ n * magneticWeight Δ e y) := by
  have hr' := zero_lt_one.trans_le hr
  have hlim := (profile_tendsto hp hA A).comp (tendsto_width_square hr')
  refine le_of_tendsto_of_tendsto (hp n _ _ _ (exterior_cons hy hd) A hA).abs
    ((hlim.abs.sqrt.mul_const _).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, narrow_width hr'] with t ht ht'
  exact split_magnetic_profile hν hS h hG hg hr ht ht' l ha he hy hd A B

theorem magnetic_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t) (ht' : r*t < 1) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) {A : Tensor} (hA : A.IsSymm) :
    |splitStress G Δ B t A x (.inl ∘ l) y -
      G (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)| ≤
      profileError G Δ B A (r*t) * r^3 * (magneticCount Δ n * magneticWeight Δ e y) := by
  have hr' := zero_lt_one.trans_le hr
  have hlim := difference_limit hp hA hr' ht
  refine le_of_tendsto_of_tendsto ((hp n _ _ _ (exterior_cons hy hd) A hA).const_sub _).abs
    ((hlim.mul_const _).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, narrow_width hr'] with u hu hu'
  exact split_magnetic_sub_profile hν hS h hG hg hr ht ht' hu hu' l ha he hy hd A B

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
