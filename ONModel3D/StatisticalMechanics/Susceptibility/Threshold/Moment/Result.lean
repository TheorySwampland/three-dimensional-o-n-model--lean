module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Estimate
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Shift

/-! Retain a first-moment power bound in any prescribed high moment.
Only one high moment on the starting wall is required, and no estimate
uses a radius larger than the terminal radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment

open QuantumFieldTheory.SpinField Planar Planar.Scaling Planar.Scaling.Thermal
open Thermal.Heated.Rigid.Truncate (high high_nonneg high_pow)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row prediction gibbsAverage freeCube)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Critical

private theorem advance {K r : ℕ} {ζ M H p A v : ℝ} (hK : 1 ≤ K) (hz : ζ ≤ 95/32)
    (hM : 0 < M) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (he : v ≤ M*p + (1/2 * (K:ℝ)^(-(95/32:ℝ))) * H)
    (hp : (r:ℝ)^ζ * p ≤ A) (hu : (r:ℝ)^ζ * H ≤ (2*(K:ℝ)^ζ*M+1)*A) :
    ((K*r:ℕ):ℝ)^ζ * v ≤ (2*(K:ℝ)^ζ*M+1)*A := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK₀ := zero_lt_one.trans_le hK'
  have hc := Real.rpow_le_rpow_of_exponent_le hK' (neg_le_neg hz)
  rw [Real.rpow_neg hK₀.le ζ] at hc
  rw [Nat.cast_mul,Real.mul_rpow hK₀.le (Nat.cast_nonneg _)]
  have hk := Real.rpow_pos_of_pos hK₀ ζ
  calc
    _ ≤ ((K:ℝ)^ζ * (r:ℝ)^ζ) * (M*p + (1/2 * ((K:ℝ)^ζ)⁻¹) * H) :=
        mul_le_mul_of_nonneg_left (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by positivity)) hH))) (by positivity)
    _ = (K:ℝ)^ζ * M * ((r:ℝ)^ζ * p) + 1/2 * ((r:ℝ)^ζ * H) := by field_simp
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hp (mul_pos hk hM).le,hu,hA]

theorem transport (P : ℕ) (hP : 128 ≤ P) {ζ : ℝ} (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 95/32) :
    ∃ (s₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ {β ν}, Row β ν → ∀ (s R : ℕ) (X : Observable) (A : ℝ),
      s₀ ≤ s → 1 ≤ s → s ≤ R → Continuous X → DependsOn X (box s : Set Site) → 0 ≤ A →
      (s:ℝ)^ζ * high β P X s ≤ A →
      (∀ n : ℕ, s ≤ n → n ≤ R → (n:ℝ)^ζ * prediction β X n ≤ A) →
      (R:ℝ)^ζ * high β P X R ≤ C * A := by
  obtain ⟨b,K,M,hb,hK,hM,hstep⟩ := estimate P hP (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨b',C,hC,hcomp⟩ := shifted
  let L := 2*(K:ℝ)^ζ*M+1
  have hK₀ : 0 < K := by omega
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨max b b',(K:ℝ)^ζ*C*L,by positivity,?_⟩
  intro β ν hν s R X A hs₀ hs hsR hX hd hA hstart hfirst
  have hsmall (j : ℕ) : s ≤ K^j*s := Nat.le_mul_of_pos_left _ (pow_pos hK₀ _)
  have hlocal (j : ℕ) : DependsOn X (box (K^j*s) : Set Site) :=
    hd.mono (Finset.coe_subset.mpr (Cut.box_subset (hsmall j)))
  have hgrid (j : ℕ) (hj : K^j*s ≤ R) :
      ((K^j*s:ℕ):ℝ)^ζ * high β P X (K^j*s) ≤ L*A := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      exact hstart.trans (le_mul_of_one_le_left hA hL)
    | succ j ih =>
      rw [pow_succ',mul_assoc] at hj ⊢
      have hr : K^j*s ≤ R := (Nat.le_mul_of_pos_left _ hK₀).trans hj
      exact advance (by omega) hζ hM (high_nonneg ..) hA
        (hstep β ν hν _ (by have := hsmall j; omega) X hX (hlocal j))
        (hfirst _ (hsmall j) hr) (ih hr)
  let j := Nat.log K (R/s)
  let r := K^j*s
  have hr : r ≤ R :=
    (Nat.le_div_iff_mul_le hs).mp (Nat.pow_log_le_self K (Nat.div_pos hsR hs).ne')
  have hR : R ≤ K*r := by
    have hl := (Nat.div_lt_iff_lt_mul hs).mp
      (Nat.lt_pow_succ_log_self (by omega : 1 < K) (R/s))
    rw [pow_succ',mul_assoc] at hl
    exact hl.le
  have ht := hcomp hν r R P X 0 ((le_max_right ..).trans (hs₀.trans (hsmall j)))
    (hs.trans (hsmall j)) hr (Stress.Fixed.Construction.Displacement.origin_mem _)
    (by omega) hX (hlocal j)
  rw [shift_zero] at ht
  have hR' := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le (α := ℝ) |>.mpr hR) hζ₀
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hR'
  refine (mul_le_mul hR' ht (high_nonneg ..) (by positivity)).trans ?_
  calc
    _ = (K:ℝ)^ζ*C*((r:ℝ)^ζ*high β P X r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hgrid j hr) (by positivity : 0 ≤ (K:ℝ)^ζ * C)).trans_eq
      (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment
