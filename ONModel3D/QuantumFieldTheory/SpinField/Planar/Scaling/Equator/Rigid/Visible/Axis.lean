module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Field

/-! The two-point ratio is common to the visible locus, so its
strict subvolume bound is uniform before positivity is propagated
to the entire cluster set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter NonGaussian ConformalFieldTheory
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Reflect (index)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Sparse.Comparison ν)

include hν hS hp h

theorem ratio (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line P 1) (hv : 0 < line Q 1) :
    line P 2 / line P 1 = line Q 2 / line Q 1 := by
  have he := even hν hS hp hP hQ hu hv h 1 ![0,0] ![axisPoint 2, 0]
    (Matrix.injective_pair_iff_ne.mpr (axis_ne two_pos))
  change (Real.sqrt (line P 1))⁻¹ ^ 2 * line P 2 =
    (Real.sqrt (line Q 1))⁻¹ ^ 2 * line Q 2 at he
  rwa [inv_pow, inv_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, ← div_eq_inv_mul,
    ← div_eq_inv_mul] at he

theorem doubling :
    ∃ d : ℝ, 1/8 < d ∧ ∀ P ∈ clusterLaws ν S p, 0 < line P 1 → d * line P 1 < line P 2 := by
  by_cases hex : ∃ P ∈ clusterLaws ν S p, 0 < line P 1
  · obtain ⟨P, hP, hu⟩ := hex
    have hh := homogeneous hν hS hp hP hu h
    have hd := subvolume hν hS hp hP hu hh
    have ht : 1/8 < line P 2 / line P 1 := by
      rw [hh.axis two_pos, mul_div_cancel_right₀ _ hu.ne',
        show (1:ℝ)/8 = 2 ^ (-(3:ℝ)) by rw [Real.rpow_neg zero_le_two]; norm_num]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [hd])
    obtain ⟨d, h₁, h₂⟩ := exists_between ht
    refine ⟨d, h₁, fun Q hQ hv => (lt_div_iff₀ hv).mp ?_⟩
    rwa [← ratio hν hS hp h hP hQ hu hv]
  exact ⟨1, by norm_num, fun Q hQ hv => (hex ⟨Q, hQ, hv⟩).elim⟩

theorem unit (hQ : Q ∈ clusterLaws ν S p) : 0 < line Q 1 := by
  obtain ⟨_, hd, hs⟩ := doubling hν hS hp h
  exact all_of_doubling hν hS hp hd hs hQ

theorem primary (hQ : Q ∈ clusterLaws ν S p) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) := by
  have hu := unit hν hS hp h hQ
  have hh := homogeneous hν hS hp hQ hu h
  have hs := hh.scales hν hS hp hQ (subvolume hν hS hp hQ hu hh) fun _ => unit hν hS hp h
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  exact ⟨hs, Ward.of_tested hr hk ha hs (cluster_orthogonal hν hS hQ)
    fun _ _ he => tested hν hS hp hQ hu h he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
