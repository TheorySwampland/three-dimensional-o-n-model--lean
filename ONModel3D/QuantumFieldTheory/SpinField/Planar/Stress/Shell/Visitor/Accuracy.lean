module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Basis

/-!
# A common row of tests for all magnetic orders and polarizations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor

open Insertion.Radial (Index color dir)
open ContactGrid (spinWord)
open scoped InnerProductSpace

variable {m J : ℕ} {a : ℕ → Spacing} {R : ℕ → ℕ+} {t : ℝ}
    {p : Point 2 × Config 2 m} {q : ℕ → Site × (Fin m → Site)}

/-- The accuracy requirement for one fine-mesh row. -/
def Accurate (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (K : Kernel 2) (Δ B : ℝ) (a : ℕ → Spacing) (J k : ℕ) (r : ℕ+) : Prop :=
  ∀ m ≤ J, ∀ (l : Fin m → Fin 2) i w, locate (a k) w ∈ zone m J →
    |sample ν Δ B z (a k) r (basis i) l w - Shear.single K Δ B (basis i) l (locate (a k) w)| ≤
      1 / ((J : ℝ) + 1)

theorem accurate_compatible (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (ha : Vanishing a) :
    Compatible a (Accurate ν z K Δ B a) := by
  intro J
  have hu := (eventually_all_finite (Set.finite_Iic J)).mpr
    (fun m _ => eventually_all.mpr fun l : Fin m → Fin 2 => eventually_all.mpr fun i =>
      samples_uniform hν hS h ha (basis i) B l J
        (by positivity : (0:ℝ) < 1 / ((J:ℝ)+1)))
  filter_upwards [hu] with t ht
  exact (eventually_all_finite (Set.finite_Iic J)).mpr
    (fun m hm => eventually_all.mpr fun l => eventually_all.mpr fun i => ht m hm l i)

/-- Convergence on every compact band with all entries in the unit ball. -/
def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (K : Kernel 2) (Δ B : ℝ) (a : ℕ → Spacing) (R : ℕ → ℕ+) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k in atTop, ∀ w, locate (a k) w ∈ zone m J → ∀ A : Tensor, (∀ i j, |A i j| ≤ 1) →
      |sample ν Δ B z (a k) (R k) A l w -
        Shear.single K Δ B A l (locate (a k) w)| ≤ ε

theorem uniform_of_accurate (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hr : ∀ᶠ k in atTop, Accurate ν z K Δ B a (u k) k (R k)) : Uniform ν z K Δ B a R := by
  intro m l J ε hε
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hu
  filter_upwards [hr, hu.eventually_ge_atTop J, hu.eventually_ge_atTop m,
    ht.eventually_le_const (by positivity : (0:ℝ) < ε / 9)] with k hk hJ hm he w hw A hA
  rw [sample_basis, single_basis hν hS h _ _ _ (zone_distinct hw), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3 × Fin 3, ε / 9 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans
        ((hk m hm l i w (zone_mono hJ hw)).trans he)
    _ = ε := by norm_num; ring

theorem Uniform.moving (hu : Uniform ν z K Δ B a R) (hν : IsFreeBoundaryState betaChi ν)
    (hS : Scaling.IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin m → Fin 2) {u : ℕ → ℕ} (ht : Tendsto u atTop atTop)
    (hq : Tendsto (fun k => locate (a (u k)) (q k)) atTop (𝓝 p))
    (hd : Function.Injective (Fin.cons p.1 p.2)) {A : ℕ → Tensor} {D : Tensor}
    (hA : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (D i j))) :
    Tendsto (fun k => sample ν Δ B z (a (u k)) (R (u k)) (A k) l (q k)) atTop
      (𝓝 (Shear.single K Δ B D l p)) := by
  obtain ⟨J, hJ⟩ := (eventually_zone hq hd).exists
  rw [single_basis hν hS h _ _ _ hd]
  have he (k : ℕ) := sample_basis ν Δ B z (a (u k)) (R (u k)) (A k) l (q k)
  simp_rw [he]
  refine tendsto_finsetSum Finset.univ fun i _ => (hA i.1 i.2).mul ?_
  have hc := (single_continuousAt hν hS h (basis i) B l hd).tendsto.comp hq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (hu l J _ (half_pos hε)), hJ,
    (Metric.tendsto_nhds.mp hc _ (half_pos hε))] with k hk hw hc'
  have hb : ∀ x y, |basis i x y| ≤ 1 := by
    intro x y
    simp only [basis, Matrix.single_apply]
    split <;> norm_num
  refine lt_of_le_of_lt (dist_triangle _ (Shear.single K Δ B (basis i) l
    (locate (a (u k)) (q k))) _) ?_
  rw [Real.dist_eq]
  exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt (hk _ hw _ hb) hc') (add_halves ε)


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
