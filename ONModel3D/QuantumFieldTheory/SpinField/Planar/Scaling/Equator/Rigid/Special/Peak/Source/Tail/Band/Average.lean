module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Patch
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the scaled patch bounds inside an arbitrary reference graph. Only the tested field must have support on that graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open scoped Topology
open StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap
open Strong.Local (index center count near inside)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}


namespace Band

variable {D U : Finset Site} {X : Site → Observable} {Y : Observable} {a : Site → ℝ}

theorem average (hu : 0 < (U.card:ℝ)) (hr : 0 < r)
    (he : ∀ σ, ∑ x ∈ U, X x σ = U.card/r * Y σ) (σ : SpinConfiguration 2) :
    Price.envelope r Y σ ≤ ∑ x ∈ U, (U.card:ℝ)⁻¹ * Price.envelope 1 (X x) σ := by
  have hc := convexOn_exp.map_sum_le (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
    (p := fun x => 2 * |X x σ|) (fun _ _ => (inv_pos.mpr hu).le)
    (by rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hu.ne']) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul,← Finset.mul_sum] at hc
  simp only [Price.envelope,div_one]
  rw [← Finset.mul_sum]
  refine le_trans (exp_le_exp.mpr ?_) hc
  have hp : |∑ x ∈ U, X x σ| ≤ ∑ x ∈ U, |X x σ| := Finset.abs_sum_le_sum_abs ..
  rw [he σ,abs_mul,abs_of_pos (div_pos hu hr)] at hp
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) (inv_pos.mpr hu).le)

theorem combine (hu : 0 < (U.card:ℝ)) (hr : 0 < r)
    (he : ∀ σ, ∑ x ∈ U, X x σ = U.card/r * Y σ)
    (hx : ∀ x, Stress.Fixed.IsBoundedObservable (X x))
    (hy : Stress.Fixed.IsBoundedObservable Y)
    (hh : ∀ x, Price.mean D a (Price.envelope 1 (X x)) ≤ C) :
    Price.mean D a (Price.envelope r Y) ≤ C := by
  let Z (x : Site) (σ : SpinConfiguration 2) :=
    (U.card : ℝ)⁻¹ * (Price.envelope 1 (X x) σ * Price.weight D a σ)
  have hw := Price.weight_bounded D a
  have hi (x) (_ : x ∈ U) : Integrable (Z x) (Report.freeLaw D).toMeasure :=
    (((Price.envelope_bounded (hx x) 1).mul hw).integrable _).const_mul _
  rw [Price.mean_eq,div_le_iff₀ (Price.mass_pos ..)]
  refine (integral_mono (((Price.envelope_bounded hy r).mul hw).integrable _)
    (integrable_finsetSum _ hi) ?_).trans ?_
  · intro σ
    simp only [Z,← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (average hu hr he σ) (Price.weight_pos ..).le
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum (g := fun _ => (U.card : ℝ)⁻¹ * (C * Price.mass D a))
    fun x _ => ?_).trans_eq ?_
  · specialize hh x
    rw [Price.mean_eq,div_le_iff₀ (Price.mass_pos ..)] at hh
    unfold Z
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel_left₀ hu.ne']

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
