module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction.Yukawa
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Power

/-! Converse to the compactness argument. A uniform two-scale
power compares the lattice price of a distant axial insertion with
the actual probe unit. It rules out an inverse-distance tail on
any cluster, including nonstationary laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction

open Critical Critical.Interaction Filter NonGaussian Threshold
open Equator.Rigid (line factor calibration tendsto_axial)
open Harmonic.Pair (axisPoint axis_ne)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {η C : ℝ}

private theorem axial_price (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^(2-η))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k:ℝ)^3 * axial ν (k*n) ≤
      pointDecayConstant * C * (k:ℝ)^(2-η) * boxDensity ν n := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs := hb n (k*n) hn (Nat.le_mul_of_pos_left _ hk)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hn'.ne',div_le_iff₀ (boxSum_pos hν _)] at hs
  have ha := axial_upper hν (Nat.mul_pos hk hn)
  rw [Nat.cast_mul,mul_pow] at ha
  calc
    _ ≤ (k:ℝ)^3 * (pointDecayConstant * boxSum ν (k*n) / ((k:ℝ)^3 * (n:ℝ)^3)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = pointDecayConstant * boxSum ν (k*n) / (n:ℝ)^3 := by field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs pointDecayConstant_pos.le)
      (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq (by unfold boxDensity; ring)

theorem line_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hC : 0 < C)
    (hb : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^(2-η)) :
    ∃ D > (0:ℝ), ∀ Q ∈ clusterLaws ν S f, ∀ k : ℕ, 1 ≤ k →
      (k:ℝ)^3 * line Q k ≤ D * (k:ℝ)^(2-η) := by
  obtain ⟨_,U,_,hU,hu⟩ := calibration hν hS hf
  have hD := pointDecayConstant_pos
  refine ⟨pointDecayConstant*C*U/2,by positivity,fun Q hQ k hk => ?_⟩
  obtain ⟨n,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  have ha := tendsto_axial hν hS hf hn ht hl (m := fun i => k*n i)
    (Nat.cast_pos.mpr hk) (tendsto_const_nhds.congr fun i => by
      rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hn i)).ne'])
  have he : (k:ℝ)^3 * (2 * line Q k) ≤ pointDecayConstant*C*(k:ℝ)^(2-η)*U := by
    refine le_of_tendsto (ha.const_mul ((k:ℝ)^3)) ?_
    filter_upwards [hu n hn ht] with i hi
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (axial_price hν hb hk (hn i))
      (show 0 ≤ factor ν S f (n i) (hn i) from sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi.2 (by positivity)
  linarith only [he]

theorem excluded_of_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hη : 0 < η) (hC : 0 < C)
    (hb : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^(2-η)) : Excluded ν S f := by
  obtain ⟨D,_,hd⟩ := line_upper hν hS hf hC hb
  intro Q hQ hp c hc
  have he (t : ℝ) (ht : 0 < t) : line Q t = c / t := by
    have hr : Critical.Interaction.radius (axisPoint t - 0) = t := by
      simp [Critical.Interaction.radius,axisPoint,Pi.single_apply,Real.sqrt_sq ht.le]
    exact (hc _ _ (axis_ne ht)).trans (by rw [hr])
  rw [he 1 one_pos,div_one] at hp
  refine incompatible_powers (cov := fun j => (j:ℝ)^3 * line Q j)
    (C := D) tendsto_natCast_atTop_atTop (sub_lt_self 2 hη) hp ?_
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with j hj
  refine ⟨?_,hd Q hQ j hj⟩
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  rw [Real.rpow_two,he _ hj']
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction
