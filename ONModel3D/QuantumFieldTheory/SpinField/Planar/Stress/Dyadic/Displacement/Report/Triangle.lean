module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single

/-!
# A two-term bound for projection errors in sixth moment
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

theorem sixth_triangle {Z : Observable} {b : ℝ} (hb : 0 ≤ b)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (h : ∀ σ, |Z σ| ≤ b * (|X σ| + |Y σ|)) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    sixth ν Z ≤ b^6 * 32 * (sixth ν X + sixth ν Y) := by
  have hx := (bounded_pow hX 6).integrable ν
  have hy := (bounded_pow hY 6).integrable ν
  have hz := (bounded_pow hZ 6).integrable ν
  have he (σ : SpinConfiguration 2) :
      |Z σ|^6 ≤ b^6 * 32 * (|X σ|^6 + |Y σ|^6) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (h σ) 6).trans ?_
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb 6)
    simpa only [show (2:ℝ)^(6-1:ℕ) = 32 by norm_num] using
      add_pow_le (abs_nonneg (X σ)) (abs_nonneg (Y σ)) 6
  refine (integral_mono hz ((hx.add hy).const_mul (b^6 * 32)) he).trans_eq ?_
  simp only [Pi.add_apply, integral_const_mul, integral_add hx hy, sixth]

theorem through {Z : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (r : ℕ) :
    moment r (X-Z) ≤ 32 * (moment r (X-Y) + moment r (Y-Z)) := by
  have h (σ : SpinConfiguration 2) :
      |(X-Z) σ| ≤ 1 * (|(X-Y) σ| + |(Y-Z) σ|) := by
    simp only [Pi.sub_apply, one_mul]
    exact abs_sub_le _ _ _
  simpa only [one_pow,one_mul] using
    sixth_triangle zero_le_one (hX.sub hY) (hY.sub hZ) (hX.sub hZ) h (freeCube (2*r))

theorem half_le {Z : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (h : ∀ σ, |Z σ| ≤ 1/2 * (|X σ| + |Y σ|))
    (hs : moment r Y = moment r X) :
    moment r Z ≤ moment r X := by
  refine (sixth_triangle (by norm_num) hX hY hZ h (freeCube (2*r))).trans_eq ?_
  change (1/2:ℝ)^6 * 32 * (moment r X + moment r Y) = moment r X
  rw [hs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
