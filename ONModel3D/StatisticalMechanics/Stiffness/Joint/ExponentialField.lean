module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialCurrent
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TestMul
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian

/-! Exponential moments of the scaled current field. The coefficients of the bonds
tend to zero with the scale, so every real multiple of the field is eventually in the
range of the exponential bound. The sum of the squared coefficients tends to the square
norm of the test. Compact support is not needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram PhaseDiagram.Infrared
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The sum of the squared bond coefficients of the current field. -/
def sampleEnergy (r : Scale) (u : Fin 3 → RealTest) : ℝ :=
  ∑ i, ∑' x : Site, (r.val⁻¹)^3 * testMul (u i) (u i) (bondPoint r i x)

theorem tendsto_sampleEnergy (u : Fin 3 → RealTest) :
    Tendsto (fun r => sampleEnergy r u) atTop (𝓝 (dot u u)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ => tendsto_bond_sum i (testMul (u i) (u i))
  simpa only [sampleEnergy, dot, testMul_apply] using h

theorem scale_sq (r : Scale) : (r.val ^ (-(3:ℝ)/2))^2 = (r.val⁻¹)^3 := by
  rw [← Real.rpow_mul_natCast r.property.le, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg r.property.le]
  norm_num

theorem tendsto_scale : Tendsto (fun r : Scale => r.val ^ (-(3:ℝ)/2)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/2 by norm_num)).comp
    (tendsto_Ioi_atTop.mp (tendsto_id (α := Scale) (x := atTop)))
  refine h.congr fun r => ?_
  simp only [Function.comp_apply, id, neg_div]

/-- Exponential moments of one field with small bond coefficients. -/
theorem exp_currentField_le {C δ : ℝ} (hC : 0 < C)
    (H : ∀ (P : Finset (Site × Fin 3)) (b : Site × Fin 3 → ℝ), (∀ x ∈ P, |b x| ≤ δ) →
      (∫ σ, Real.exp (∑ x ∈ P, b x * current β T x.2 x.1 σ) ∂ν.toMeasure) ≤
        Real.exp (C * ∑ x ∈ P, b x ^ 2))
    (r : Scale) (u : Fin 3 → RealTest) (t : ℝ)
    (ht : ∀ i, |t| * r.val ^ (-(3:ℝ)/2) * sampleNorm (u i) ≤ δ) :
    (∫ σ, Real.exp (t * currentField β T r u σ) ∂ν.toMeasure) ≤
      Real.exp (C * (t^2 * sampleEnergy r u)) := by
  let ρ := r.val ^ (-(3:ℝ)/2)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg r.property.le _
  let b (p : Site × Fin 3) : ℝ := t * ρ * u p.2 (bondPoint r p.2 p.1)
  let A (S : Finset Site) (σ : SpinConfiguration N) : ℝ :=
    ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 3)), b p * current β T p.2 p.1 σ
  have hA (S : Finset Site) (σ : SpinConfiguration N) : A S σ = t * (ρ * ∑ i, ∑ x ∈ S,
      u i (bondPoint r i x) * current β T i x σ) := by
    simp only [A, b, Finset.sum_product_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  refine exponential_bound_of_limit (l := atTop) (A := A)
    (fun S => continuous_finsetSum _ fun p _ => continuous_const.mul
      (Ward.continuous_current p.2 p.1))
    (continuous_const.mul (continuous_currentField r u)) (ae_of_all _ fun σ => ?_) fun S => ?_
  · simp only [hA]
    refine Tendsto.const_mul t (Tendsto.const_mul ρ ?_)
    exact tendsto_finsetSum _ fun i _ => (summable_bond r i (u i) σ).hasSum
  · refine (H _ b fun p _ => ?_).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hC.le))
    · rw [abs_mul, abs_mul, abs_of_nonneg hρ]
      exact (mul_le_mul_of_nonneg_left (abs_le_sampleNorm _ _)
        (mul_nonneg (abs_nonneg t) hρ)).trans (ht p.2)
    · have hs (i : Fin 3) : Summable fun x : Site =>
          (r.val⁻¹)^3 * testMul (u i) (u i) (bondPoint r i x) :=
        (summable_abs_bond r i _).of_abs.mul_left _
      rw [Finset.sum_product_right, sampleEnergy, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have he (x : Site) : b (x,i) ^ 2 =
          t^2 * ((r.val⁻¹)^3 * testMul (u i) (u i) (bondPoint r i x)) := by
        rw [testMul_apply, ← scale_sq]
        simp only [b, ρ]
        ring
      simp only [he]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      refine (hs i).sum_le_tsum S fun x _ => ?_
      rw [testMul_apply]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr r.property.le) 3) (mul_self_nonneg _)

/-- Every real multiple of the current field is eventually sub-Gaussian. -/
theorem exists_currentField_exponential_bound (hβ : 0 < β) (hν : IsPhase β ν)
    (hT : T.adjoint = -T) : ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin 3 → RealTest) (K : ℝ), dot u u < K →
      ∀ t : ℝ, ∀ᶠ r in atTop, (∫ σ, Real.exp (t * currentField β T r u σ) ∂ν.toMeasure) ≤
        Real.exp (C * t^2 * K) := by
  obtain ⟨C, δ, hC, hδ, H⟩ := exists_current_exponential_bound hβ hν hT
  refine ⟨C, hC, fun u K hK t => ?_⟩
  have h1 : ∀ᶠ r : Scale in atTop, ∀ i, |t| * r.val ^ (-(3:ℝ)/2) * sampleNorm (u i) ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    have h := (tendsto_scale.const_mul |t|).mul_const (sampleNorm (u i))
    rw [mul_zero, zero_mul] at h
    exact h.eventually (eventually_le_nhds hδ)
  filter_upwards [h1, (tendsto_sampleEnergy u).eventually (eventually_le_nhds hK)] with r hr he
  refine (exp_currentField_le hC H r u t hr).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg t)) hC.le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
