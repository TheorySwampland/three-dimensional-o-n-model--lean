module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Normal

/-! Parallel mirrors of the full thermal free state share one moment
measure. A normal step multiplies its tail by the heat difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Displacement
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 shift incr mem_shift)
open StatisticalMechanics.Stiffness.Continuity (pair_moments)
open Shell (mirror mirror_nonneg)

variable (b : Length.Band) {X : Observable} {r s : ℕ}

private theorem moments (hX : InBox (XY.freeState b) r X) {h : ℕ} (hr : r ≤ h) :
    ∃ m : FiniteMeasure Displacement.I, ∀ j : ℕ,
      (∫ t, (t:ℝ)^j ∂m.toMeasure) =
        axis.reflectedCov (XY.freeState b).toMeasure (2*h+j) X := by
  have hm := (Length.input b).reflected
  have ht : IsLocalL2 (XY.freeState b).toMeasure (axis.mirror 0 '' (box r : Set Site))
      (axis.reflect 0 X) := hX.pullback (axis.mirror_preserving hm 0)
  have hsub : axis.mirror 0 '' (box r : Set Site) ⊆ {x | -(2 * h : ℤ) ≤ axis.ht x} := by
    rintro _ ⟨x,hx,rfl⟩
    change -(2 * h : ℤ) ≤ axis.ht (axis.mirror 0 x)
    rw [Normal.ht_mirror,axis,Normal.axis_ht]
    have := coord_le hx 2
    omega
  obtain ⟨m,he⟩ := pair_moments axis hm ((box r).finite_toSet.image _) hsub ht
  refine ⟨m,fun j => ?_⟩
  rw [he]
  change axis.reflectedCov (XY.freeState b).toMeasure (-(2 * h : ℤ) - j) (axis.reflect 0 X) = _
  rw [Normal.reflectedCov_reflect_zero axis hm _ hX.memLp]
  congr 1
  omega

private theorem square_increment (hX : InBox (XY.freeState b) r X) (hs : r < s) :
    mirror (XY.freeState b) (incr (step 2) X) s ^ 2 =
      axis.reflectedCov (XY.freeState b).toMeasure (2*s-2) X +
        axis.reflectedCov (XY.freeState b).toMeasure (2*s) X -
        2 * axis.reflectedCov (XY.freeState b).toMeasure (2*s-1) X := by
  have hm := (Length.input b).reflected
  have hz : (∫ σ, incr (step 2) X σ ∂(XY.freeState b).toMeasure) = 0 := by
    have hi := (mem_shift hm (step 2) hX.memLp).integrable (by norm_num)
    have hmean : (∫ σ, shift (step 2) X σ ∂(XY.freeState b).toMeasure) =
        ∫ σ, X σ ∂(XY.freeState b).toMeasure :=
      Transfer.invariant (hm.stationary _) hX.measurable
    simp only [incr,Pi.sub_apply]
    rw [integral_sub hi (hX.memLp.integrable (by norm_num)),hmean,sub_self]
  rw [square b (difference_inBox b hX 2) hs,hz,zero_pow (by decide : 2 ≠ 0),add_zero]
  simpa only [Nat.cast_one,one_smul,mul_one,axis,Normal.axis_v,step] using
    axis.reflectedCov_incr hm (2*s) 1 hX.memLp

theorem normal (hX : InBox (XY.freeState b) r X) {h : ℕ} (hr : r ≤ h) (hs : h < s) :
    mirror (XY.freeState b) (incr (step 2) X) s ≤
      (1 / ((s-h : ℕ) : ℝ)) * mirror (XY.freeState b) X h := by
  obtain ⟨m,hm⟩ := moments b hX hr
  let d := s - h - 1
  have he : s = h + (d+1) := by dsimp [d]; omega
  have hc := heat_square_le m d
  rw [hm,hm,hm,hm,Nat.cast_zero,add_zero,
    show 2 * (h : ℤ) + ↑(2*d) = 2*s-2 by omega,
    show 2 * (h : ℤ) + ↑(2*d+2) = 2*s by omega,
    show 2 * (h : ℤ) + ↑(2*d+1) = 2*s-1 by omega] at hc
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (mirror_nonneg ..))
  rw [square_increment b hX (by omega),mul_pow,square b hX hr,
    show s-h = d+1 by omega,Nat.cast_add,Nat.cast_one]
  exact hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
