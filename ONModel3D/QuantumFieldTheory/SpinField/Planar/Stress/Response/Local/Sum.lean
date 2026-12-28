module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Region
import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! The sum over root cells preserves a uniform prediction estimate.
There is one factor of the physical cell volume per root, independently
of the number of labels in the local chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

namespace Region

variable (R : Region u)

private theorem majorant : ∃ g : RealTest, HasCompactSupport ⇑g ∧
    (∀ x, 0 ≤ g x) ∧ (∀ x ∈ R.carrier, g x = 1) := by
  obtain ⟨M, hM, he⟩ := R.apart.compact.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : Point 2) := ⟨M, M+1, hM, lt_add_one M⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.hasCompactSupport, b.nonneg',
    fun x hx => b.one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact he x hx

theorem finite (b : Spacing) : {x : Site | position b x ∈ R.carrier}.Finite := by
  obtain ⟨g, hg, _, he⟩ := R.majorant
  exact (finite_position_support b hg).subset
    (fun x hx => (he _ hx).trans_ne one_ne_zero)

def roots (b : Spacing) : Finset Site := by
  classical
  exact (R.finite b).toFinset

theorem mem_roots (b : Spacing) (x : Site) : x ∈ R.roots b ↔ position b x ∈ R.carrier := by
  classical
  exact (R.finite b).mem_toFinset

theorem volume_bound : ∃ C : ℝ, 0 < C ∧
    ∀ n, (∑ _x ∈ R.roots (mesh n), (mesh n).val ^ 3) ≤ C := by
  obtain ⟨g, _, hn, he⟩ := R.majorant
  obtain ⟨C, hC⟩ := (Critical.tendsto_gridMass mesh_vanishing g).bddAbove_range
  refine ⟨|C| + 1, by positivity, fun n => ?_⟩
  have hs : HasSum (fun x : Site => (mesh n).val ^ 3 * g (position (mesh n) x))
      (gridMass (mesh n) g) := gridMass_hasSum _ _
  refine (Finset.sum_congr (s₂ := R.roots (mesh n)) rfl (fun x hx =>
    (show (mesh n).val ^ 3 = (mesh n).val ^ 3 * g (position (mesh n) x)
      by rw [he _ ((R.mem_roots _ x).mp hx), mul_one]))).trans_le ?_
  refine (hs.summable.sum_le_tsum _ (fun x _ =>
    mul_nonneg (pow_nonneg (mesh n).property.le _) (hn _))).trans ?_
  rw [hs.tsum_eq]
  exact ((hC (Set.mem_range_self n)).trans (le_abs_self C)).trans
    (le_add_of_nonneg_right zero_le_one)

/-- A family of local root insertions. -/
def total (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (r : ℝ) (Y : Site → Observable) : ℝ :=
  ∑ x ∈ R.roots (mesh n), (mesh n).val ^ 3 * packet ν z (mesh n) (Y x) x u r

theorem comparison_uniform (hν : IsFreeBoundaryState betaChi ν)
    (hw : WallComparison ν) (hp : SpinPrediction z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℝ, |r| ≤ 1 → (mesh n).val + 7 * |r| ≤ R.margin.radius →
      ∀ Y : Site → Observable, ∀ B : ℝ, 0 ≤ B →
        (∀ x ∈ R.roots (mesh n), Measurable (Y x) ∧ Integrable (Y x) ν.toMeasure ∧
          DependsOn (Y x) (box ⌊ρ * n⌋₊ : Set Site) ∧ prediction (Y x) ⌊ρ * n⌋₊ ≤ B) →
        |R.total ν z n r Y| ≤ C * B := by
  obtain ⟨ρ, hρ, C, hC, he⟩ := R.apart.comparison_uniform hν hw hp
  obtain ⟨V, hV, hv⟩ := R.volume_bound
  refine ⟨ρ, hρ, V*C, mul_pos hV hC, ?_⟩
  filter_upwards [he] with n hn r hr hδ Y B hB hY
  rw [mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm)
      (mul_le_mul_of_nonneg_right (hv n) (mul_nonneg hC.le hB))))
  intro x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hY x hx
  rw [abs_mul, abs_of_pos (pow_pos (mesh n).property _)]
  exact mul_le_mul_of_nonneg_left
    ((hn r hr hδ x ((R.mem_roots _ x).mp hx) (Y x) h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left h₄ hC.le))
    (pow_nonneg (mesh n).property.le _)

theorem comparison (hν : IsFreeBoundaryState betaChi ν)
    (hw : WallComparison ν) (hp : SpinPrediction z)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Y : Site → Observable, ∀ B : ℝ, 0 ≤ B →
        (∀ x ∈ R.roots (mesh n), Measurable (Y x) ∧ Integrable (Y x) ν.toMeasure ∧
          DependsOn (Y x) (box ⌊ρ * n⌋₊ : Set Site) ∧ prediction (Y x) ⌊ρ * n⌋₊ ≤ B) →
        |R.total ν z n (r n) Y| ≤ C * B := by
  obtain ⟨ρ, hρ, C, hC, hc⟩ := R.comparison_uniform hν hw hp
  have ht : Tendsto (fun n => (mesh n).val + 7 * |r n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_add] using mesh_vanishing.add (hr.abs.const_mul 7)
  refine ⟨ρ, hρ, C, hC, ?_⟩
  filter_upwards [hc, ht.eventually_le_const R.margin.pos,
    hr.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1)] with n hn hδ hu
  exact hn _ hu hδ

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
