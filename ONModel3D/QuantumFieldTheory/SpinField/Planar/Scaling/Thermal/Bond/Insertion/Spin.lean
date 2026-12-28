module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Ginibre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sampling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! One nonnegative smooth test can sample exactly one original spin.
Ginibre for two magnetic dipoles therefore orients the true centered
heat bond against every compact nonnegative magnetic pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped InnerProductSpace

variable {ν : State} {S : LatticeFamily}

theorem spin_test (hS : IsRawField S) (z : Spacing → Spacing) (δ : Spacing) (x : Site) :
    ∃ g : RealTest, Collision.Window g ∧ ∀ σ : SpinConfiguration 2,
      magnetic ((z δ).val • S δ σ) g = (XY.point (σ x) : ℂ) := by
  let b : ContDiffBump (latticePoint δ.val x) :=
    ⟨δ.val/2, δ.val, half_pos δ.property, half_lt_self δ.property⟩
  let c := δ.val ^ 3 * (z δ).val
  have hc : 0 < c := mul_pos (pow_pos δ.property _) (z δ).property
  let g : RealTest := c⁻¹ • b.hasCompactSupport.toSchwartzMap b.contDiff
  have he (y) : g y = c⁻¹ * b y := rfl
  refine ⟨g,⟨HasCompactSupport.smul_left (f := fun _ => c⁻¹) b.hasCompactSupport,
    fun y => (he y).symm ▸ mul_nonneg (inv_pos.mpr hc).le (b.nonneg' y)⟩,fun σ => ?_⟩
  rw [← (Collision.hasSum_magnetic hS z δ σ g).tsum_eq, tsum_eq_single x]
  · have hh : b (latticePoint δ.val x) = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    rw [he, hh, mul_one, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  · intro y hy
    have hh : 1 ≤ ‖y - x‖ := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hy)
      refine le_trans ?_ (norm_le_pi_norm (y-x) i)
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hi
    have hd : b.rOut ≤ dist (latticePoint δ.val y) (latticePoint δ.val x) := by
      rw [dist_eq_norm, show latticePoint δ.val y - latticePoint δ.val x =
        latticePoint δ.val (y-x) by funext i; simp [latticePoint, mul_sub], norm_sample_site]
      exact le_mul_of_one_le_right δ.property.le hh
    rw [he, b.zero_of_le_dist hd, mul_zero, mul_zero, Complex.ofReal_zero, zero_mul]

theorem bond_test (hS : IsRawField S) (z : Spacing → Spacing) (δ : Spacing)
    (e : LatticeBond) :
    ∃ H : Infrared.Dipole, H.Admissible ∧ Infrared.sample hS z δ H = bondValue 2 e := by
  obtain ⟨g,hg,hg'⟩ := spin_test hS z δ e.1
  obtain ⟨k,hk,hk'⟩ := spin_test hS z δ (target e)
  refine ⟨(g,k),⟨hg,hk⟩,?_⟩
  apply ContinuousMap.ext
  intro σ
  simp only [Infrared.sample, ContinuousMap.coe_mk, Infrared.Dipole.read, hg', hk',
    bondValue_apply, XY.inner_eq, div_eq_mul_inv, XY.re, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem bond_dipole_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (δ : Spacing) (x : Site)
    {H : Infrared.Dipole} (hH : H.Admissible) :
    0 ≤ ∫ σ, Unit.U ν x σ * Infrared.sample hS z δ H σ ∂ν.toMeasure := by
  obtain ⟨A,hA,he⟩ := bond_test hS z δ (x,0)
  have hp : 0 ≤ Infrared.dipoleCov (law ν S z δ) A H := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact Infrared.law_dipoleCov_nonneg NonGaussian.Threshold.betaChi_pos.le hS z δ hA hH
  rw [← Infrared.sample_pair ν hS z δ, he] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
