module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Matrix
import Mathlib.Data.Nat.Choose.Bounds

/-! Powers of a matrix with identity constant part grow polynomially in every
finite jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open MvPowerSeries Finset
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Degree" => Fin r →₀ ℕ

/-- The size of the coefficients in one finite jet. -/
def jetSize (M : ℕ) (f : MvPowerSeries (Fin r) ℝ) : ℝ := ∑ c ∈ Jet.box (Fin r) M, |coeff c f|

theorem jetSize_nonneg (M : ℕ) (f : R) : 0 ≤ jetSize M f := sum_nonneg fun _ _ => abs_nonneg _

private theorem degree_split {c : Degree} {a : Degree × Degree} (ha : a ∈ antidiagonal c) :
    a.1.degree + a.2.degree = c.degree := by
  simpa only [map_add] using congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.mp ha)

private theorem power_low {N : Matrix I I R} (hN : ∀ i j, constantCoeff (N i j) = 0) (t : ℕ)
    (c : Degree) (hc : c.degree < t) (i j : I) : coeff c ((N^t) i j) = 0 := by
  induction t generalizing c i j with
  | zero => omega
  | succ t ih =>
    rw [pow_succ,Matrix.mul_apply,map_sum]
    refine sum_eq_zero fun h _ => ?_
    rw [coeff_mul]
    refine sum_eq_zero fun a ha => ?_
    have hd := degree_split ha
    by_cases hlt : a.1.degree < t
    · rw [ih _ hlt i h,zero_mul]
    · have hz : a.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      rw [hz,coeff_zero_eq_constantCoeff_apply,hN,mul_zero]

theorem power_size {S : Matrix I I R} (hS : constantCoeff.mapMatrix S = 1) (M : ℕ) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (i j : I), jetSize M ((S^n) i j) ≤ C*(n+1:ℝ)^N := by
  let N := S-1
  have hN (i j) : constantCoeff (N i j) = 0 := by
    have h : constantCoeff.mapMatrix N = 0 := by rw [map_sub,hS,map_one,sub_self]
    exact congrFun (congrFun h i) j
  let D := (Jet.box (Fin r) M).sup Finsupp.degree
  let C := ∑ t ∈ range (D+1), ∑ i, ∑ j, jetSize M ((N^t) i j)
  refine ⟨D,C,sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => jetSize_nonneg ..,?_⟩
  intro n i j
  have hp : (S^n) i j = ∑ t ∈ range (n+1), (n.choose t:R) * (N^t) i j := by
    have h : S = N+1 := (sub_add_cancel _ _).symm
    conv_lhs => rw [h,(Commute.one_right N).add_pow,Matrix.sum_apply]
    refine sum_congr rfl fun t _ => ?_
    rw [one_pow,mul_one,← nsmul_eq_mul',Matrix.smul_apply,nsmul_eq_mul]
  have hc (c) (hc : c ∈ Jet.box (Fin r) M) :
      |coeff c ((S^n) i j)| ≤ (n+1:ℝ)^D*∑ t ∈ range (D+1), |coeff c ((N^t) i j)| := by
    have he : coeff c ((S^n) i j) = ∑ t ∈ range (min n D+1), (n.choose t:ℝ)*coeff c ((N^t) i j) := by
      rw [hp,map_sum]
      symm
      have hs (t : ℕ) : coeff c ((n.choose t:R)*(N^t) i j) = (n.choose t:ℝ)*coeff c ((N^t) i j) := by
        rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
      simp only [hs]
      refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left ..))) fun t ht ht' => ?_
      have hDt : D < t := by
        by_contra! h
        exact ht' (mem_range.mpr (Nat.lt_succ_of_le (le_min (Nat.lt_succ_iff.mp (mem_range.mp ht)) h)))
      rw [power_low hN t c ((le_sup hc : c.degree ≤ D).trans_lt hDt),mul_zero]
    rw [he,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun t ht => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (min_le_right ..)))
        fun _ _ _ => by positivity))
    have htD : t ≤ D := (Nat.lt_succ_iff.mp (mem_range.mp ht)).trans (min_le_right ..)
    rw [abs_mul,Nat.abs_cast]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      (n.choose t:ℝ) ≤ (n:ℝ)^t := by exact_mod_cast Nat.choose_le_pow n t
      _ ≤ (n+1:ℝ)^t := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) htD
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum,sum_comm,mul_comm]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun t _ => ?_) (by positivity)
  exact (single_le_sum (f := fun j => jetSize M ((N^t) i j)) (fun _ _ => jetSize_nonneg ..)
    (mem_univ j)).trans (single_le_sum (f := fun i => ∑ j, jetSize M ((N^t) i j))
      (fun _ _ => sum_nonneg fun _ _ => jetSize_nonneg ..) (mem_univ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
