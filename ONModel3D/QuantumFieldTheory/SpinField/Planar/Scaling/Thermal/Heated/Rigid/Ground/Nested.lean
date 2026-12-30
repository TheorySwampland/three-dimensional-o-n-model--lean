module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Reading

/-! Comparison of the high prediction at nested radii. The
constant is common to all orders and all free rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open NonGaussian (betaChi)
open Detect (Row gibbsAverage freeCube prediction)
open Truncate (Strong high high_pow high_nonneg)
open Heated.Insertion (Base centered centered_bound centered_depends centered_continuous)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {β C A : ℝ} {X : Observable} {r R k : ℕ}

open Detect.Displacement.Posterior (normMoment)

theorem high_nested :
    ∃ b : ℕ, ∃ C > (0:ℝ), ∀ β μ, Row β μ → ∀ r R : ℕ, b ≤ r → 2*r ≤ R →
      ∀ k : ℕ, 0 < k → ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
        high β k X R ≤ C * high β k X r := by
  obtain ⟨b,C,A,h⟩ := Detect.Displacement.Posterior.costs Current.bounded_twist
  refine ⟨b,max 1 C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro β μ hμ r R hr hR k hk X hX hd
  have hc := h β ⟨hμ.pos,hμ.le⟩
  have hr₀ := hc.lower.trans hr
  let F := gibbsAverage β (box (r-1)) X
  have hF : Continuous F := continuous_update _ hX
  have hs : DependsOn F (box r : Set Site) :=
    (Detect.wall_dependsOn (by omega : 0 < r) hX.measurable hd).mono
      (Finset.coe_subset.mpr Finset.sdiff_subset)
  have ht := Truncate.Moment.outer_moment hc hr hR hF hs hk
  have he : high β k F R = high β k X R := by
    unfold high F
    rw [Detect.gibbsAverage_tower (Cut.box_subset (by omega)) (.of_continuous hX)]
  rw [he] at ht
  have hu : C ≤ (max 1 C)^k :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left ..) hk.ne')
  have hn := high_nonneg β k X r
  refine le_of_pow_le_pow_left₀ hk.ne' (mul_nonneg (zero_le_one.trans (le_max_left ..)) hn) ?_
  rw [mul_pow,high_pow β hk X r]
  exact ht.trans (mul_le_mul_of_nonneg_right hu (integral_nonneg fun _ => by positivity))

theorem high_plain (β : ℝ) (R : ℕ) (hk : 0 < k) (hA : 0 ≤ A)
    (h : ∀ σ, |X σ| ≤ A) : high β k X R ≤ A := by
  have he (σ) : |gibbsAverage β (box (R-1)) X σ| ≤ A := by
    simpa only [gibbsAverage,probReal_univ,mul_one,Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := X) (μ := (updateLaw β (box (R-1)) σ).toMeasure)
        (C := A) (.of_forall fun τ => (Real.norm_eq_abs _).trans_le (h τ))
  refine le_of_pow_le_pow_left₀ hk.ne' hA ?_
  rw [high_pow β hk]
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const (A^k))
    (.of_forall fun σ => pow_le_pow_left₀ (abs_nonneg _) (he σ) k)).trans_eq ?_
  simp

theorem high_smul (β : ℝ) (R : ℕ) (hk : 0 < k) (t : ℝ) (X : Observable) :
    high β k (t • X) R = |t| * high β k X R := by
  have he (σ) : gibbsAverage β (box (R-1)) (t • X) σ =
      t * gibbsAverage β (box (R-1)) X σ := integral_const_mul t X
  apply (pow_left_inj₀ (high_nonneg ..)
    (mul_nonneg (abs_nonneg _) (high_nonneg ..)) hk.ne').mp
  rw [high_pow β hk,mul_pow,high_pow β hk]
  simp only [he,abs_mul,mul_pow,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end
