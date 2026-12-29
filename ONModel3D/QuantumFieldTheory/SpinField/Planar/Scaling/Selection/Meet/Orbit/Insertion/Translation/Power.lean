module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Convolution
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Tactic.FieldSimp

/-! # Euler identity for the finite Gibbs density

Total degree acts as a derivation on products of formal series.
For the finite exponential only the terms through the degree
of the requested coefficient contribute. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel r A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι]

open MvPowerSeries

@[expose] def mark (h : Row ι hk) : Row ι hk := fun d => (d.degree : ℝ) • h d

local notation "Power" => MvPowerSeries ι (Module.End ℝ (regular hk))

private def scale (x : Power) : Power := fun d => (d.degree : ℝ) • coeff d x

private theorem scale_mul (x y : Power) : scale (x*y) = scale x * y + x * scale y := by
  ext d : 1
  rw [map_add,coeff_mul,coeff_mul]
  change (d.degree : ℝ) • coeff d (x*y) = _
  rw [coeff_mul,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  change _ = ((a.1.degree : ℝ) • coeff a.1 x) * coeff a.2 y +
    coeff a.1 x * ((a.2.degree : ℝ) • coeff a.2 y)
  rw [smul_mul_assoc,mul_smul_comm,← add_smul,← Nat.cast_add,← map_add,mem_antidiagonal.mp ha]

private theorem scale_power (x : Power) (hc : Commute x (scale x)) (n : ℕ) :
    scale (x^(n+1)) = ((n+1:ℕ):ℝ) • (scale x * x^n) := by
  induction n with
  | zero => rw [pow_one,pow_zero,mul_one,Nat.cast_one,one_smul]
  | succ n ih =>
    rw [pow_succ x (n+1),scale_mul,ih,smul_mul_assoc,mul_assoc,← pow_succ,
      (hc.pow_left (n+1)).eq,Nat.cast_succ (n+1),add_smul,one_smul]

private theorem scale_coefficient (x : Power) (hc : Commute x (scale x)) (hx : constantCoeff x = 0)
    (d : ι →₀ ℕ) :
    (d.degree:ℝ) • coeff d (∑ n ∈ range (d.degree+1), (n.factorial:ℝ)⁻¹ • x^n) =
      coeff d (scale x * ∑ n ∈ range (d.degree+1), (n.factorial:ℝ)⁻¹ • x^n) := by
  let F (n : ℕ) := (n.factorial:ℝ)⁻¹ • x^n
  change _ • coeff d (∑ n ∈ range (d.degree+1), F n) =
    coeff d (scale x * ∑ n ∈ range (d.degree+1), F n)
  have h (n : ℕ) : (d.degree:ℝ) • coeff d (F (n+1)) =
      coeff d (scale x * F n) := by
    have hh : ((n+1).factorial:ℝ)⁻¹ * ((n+1:ℕ):ℝ) = (n.factorial:ℝ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
    unfold F
    rw [mul_smul_comm,coefficient_power]
    change _ = (n.factorial:ℝ)⁻¹ • coeff d (scale x * x^n)
    rw [smul_comm]
    change _ • coeff d (scale (x^(n+1))) = _
    rw [scale_power x hc]
    change _ • (((n+1:ℕ):ℝ) • coeff d (scale x * x^n)) = _
    rw [smul_smul,hh]
  have hzero : (d.degree:ℝ) • coeff d (F 0) = 0 := by
    unfold F
    rw [coefficient_power,pow_zero,coeff_one]
    split
    · subst d
      simp
    simp
  have hz : coeff d (scale x * F d.degree) = 0 := by
    rw [← h]
    unfold F
    rw [coefficient_power]
    have he := coeff_of_lt_order ((show (d.degree:ℕ∞) < (↑(d.degree+1) : ℕ∞)
      by exact_mod_cast Nat.lt_succ_self _).trans_le
        (le_order_pow_of_constantCoeff_eq_zero (d.degree+1) hx))
    rw [he,smul_zero,smul_zero]
  rw [mul_sum,map_sum,map_sum,smul_sum,sum_range_succ',sum_range_succ
    (fun n => coeff d (scale x * F n)),hzero,hz]
  exact congrArg (· + 0) (sum_congr rfl fun n _ => h n)

theorem boltzmann_mark (e : Estimates hk) (h : Row ι hk) (h₀ : h 0 = 0) :
    mark (boltzmann e h h₀).entry = convolve (mark h) (boltzmann e h h₀).entry := by
  have he : scale (generator h) = generator (mark h) := by
    apply MvPowerSeries.ext
    intro d
    apply LinearMap.ext
    intro f
    change (d.degree:ℝ) • times (h d) f = times ((d.degree:ℝ) • h d) f
    rw [times_comm _ f,times_comm _ f]
    exact (map_smul (multiply f) _ _).symm
  have hc : Commute (generator h) (scale (generator h)) := by
    rw [he]
    exact generator_commute _ _
  funext d
  have hj := scale_coefficient (generator h) hc (const_generator h h₀) d
  rw [he] at hj
  change _ • coeff d (LocalTest.jet h d.degree) = coeff d (generator (mark h) * LocalTest.jet h d.degree) at hj
  rw [coeff_mul] at hj
  let z : regular hk := ⟨_,regular_one e⟩
  have hp := DFunLike.congr_fun hj z
  rw [LinearMap.sum_apply] at hp
  refine hp.trans ?_
  refine sum_congr rfl fun a ha => ?_
  have hl : a.2.degree ≤ d.degree :=
    Finsupp.degree_mono (le_add_self.trans_eq (mem_antidiagonal.mp ha))
  rw [← jet_coeff h h₀ a.2 _ hl]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation
end
