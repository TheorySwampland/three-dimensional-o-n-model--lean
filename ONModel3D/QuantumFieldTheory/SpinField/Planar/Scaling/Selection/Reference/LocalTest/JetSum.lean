module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Coefficient
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Tactic.Positivity

/-! The truncated exponential obeys the Cauchy product up to the requested total order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι]

section Taylor

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] [DecidableEq ι]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

local notation "R" => MvPowerSeries ι (Module.End ℝ E)

theorem coefficient_power (h : MvPowerSeries ι (Module.End ℝ E)) (d : ι →₀ ℕ) (n : ℕ) (s : ℝ) :
    coeff d (s • h^n) = s • coeff d (h^n) := rfl

theorem cutoff_pair (x y : MvPowerSeries ι (Module.End ℝ E)) (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (d : ι →₀ ℕ) (a b : ℕ) (ha : d.degree < a + b) :
    coeff d (x^a * y^b) = 0 := by
  have h₁ := le_order_pow_of_constantCoeff_eq_zero a hx
  have h₂ := le_order_pow_of_constantCoeff_eq_zero b hy
  exact coeff_of_lt_order ((show (d.degree:ℕ∞) < (a:ℕ∞)+b by exact_mod_cast ha).trans_le
    ((add_le_add h₁ h₂).trans le_order_mul))

theorem factorial_ratio (i j : ℕ) :
    (((i+j).factorial:ℝ)⁻¹) * ((i+j).choose i:ℝ) =
      ((i.factorial:ℝ)⁻¹) * ((j.factorial:ℝ)⁻¹) := by
  have ht : ((i+j).choose i:ℝ) * i.factorial * j.factorial = ((i+j).factorial:ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hp : (i.factorial:ℝ) ≠ 0 := by positivity
  have hq : (j.factorial:ℝ) ≠ 0 := by positivity
  have hr : ((i+j).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  exact ht

theorem diagonal_binomial (x y : R) (hc : Commute x y) (n : ℕ) :
    (n.factorial:ℝ)⁻¹ • (x + y)^n =
      ∑ p ∈ antidiagonal n, ((p.1.factorial:ℝ)⁻¹) • x^p.1 * (((p.2.factorial:ℝ)⁻¹) • y^p.2) := by
  rw [hc.add_pow',smul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← mem_antidiagonal.mp ha,smul_mul_assoc,mul_smul_comm,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,smul_smul,factorial_ratio]

theorem partial_exponential (x y : R) (hc : Commute x y) (N : ℕ) :
    ∑ n ∈ range (N+1), ((n.factorial:ℝ)⁻¹) • (x+y)^n =
      ∑ a ∈ (range (N+1) ×ˢ range (N+1)) with a.1+a.2 ≤ N,
        ((a.1.factorial:ℝ)⁻¹) • x^a.1 * (((a.2.factorial:ℝ)⁻¹) • y^a.2) := by
  simp_rw [diagonal_binomial x y hc]
  rw [sum_sigma']
  refine sum_nbij' (fun c => c.2) (fun a => ⟨a.1+a.2,a⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,⟨i,j⟩⟩ hm
    simp only [mem_sigma,mem_antidiagonal,mem_range,mem_product,mem_filter] at hm ⊢
    omega
  · rintro ⟨i,j⟩ hm
    simp only [mem_sigma,mem_antidiagonal,mem_range,mem_product,mem_filter] at hm ⊢
    exact ⟨by omega,trivial⟩
  · rintro ⟨d,a⟩ hm
    obtain ⟨_,ha⟩ := mem_sigma.mp hm
    simp only [mem_antidiagonal] at ha
    rw [ha]
  · exact fun _ _ => rfl
  exact fun _ _ => rfl

end Taylor

variable (e : Estimates hk) (h k : (ι →₀ ℕ) → regular hk)

theorem boltzmann_add (h0 : h 0 = 0) (k0 : k 0 = 0) :
    (boltzmann e (h+k) (by rw [Pi.add_apply,h0,k0,add_zero])).operator =
      (boltzmann e h h0).operator * (boltzmann e k k0).operator := by
  apply MvPowerSeries.ext
  intro d
  have hm : coeff d ((boltzmann e h h0).operator * (boltzmann e k k0).operator) =
      coeff d (jet h d.degree * jet k d.degree) := by
    rw [coeff_mul,coeff_mul]
    refine sum_congr rfl fun a ha => ?_
    have he := mem_antidiagonal.mp ha
    rw [boltzmann_operator _ _ _ _ _ (Finsupp.degree_mono (le_self_add.trans_eq he)),
      boltzmann_operator _ _ _ _ _ (Finsupp.degree_mono (le_add_self.trans_eq he))]
  rw [hm,boltzmann_operator _ _ _ _ _ le_rfl]
  rw [jet,generator_add]
  rw [partial_exponential _ _ (generator_commute h k) d.degree]
  rw [jet,jet,sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  rw [map_sum,map_sum]
  refine sum_subset (filter_subset _ _) ?_
  intro a ha hn
  have hl : d.degree < a.1 + a.2 := lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨ha,hle⟩)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  change ((a.1.factorial:ℝ)⁻¹ * (a.2.factorial:ℝ)⁻¹) • coeff d
    (generator h ^ a.1 * generator k ^ a.2) = _
  rw [cutoff_pair _ _ (const_generator h h0) (const_generator k k0) _ _ _ hl,smul_zero]

theorem entry_add (h0 : h 0 = 0) (k0 : k 0 = 0) (d : ι →₀ ℕ) :
    (boltzmann e (h+k) (by rw [Pi.add_apply,h0,k0,add_zero])).entry d =
      ∑ c ∈ antidiagonal d,
        times ((boltzmann e h h0).entry c.1) ((boltzmann e k k0).entry c.2) := by
  let oneTest : regular hk := ⟨_,regular_one e⟩
  have ht (x : regular hk) : multiply x oneTest = x :=
    (times_comm _ _).trans (DFunLike.congr_fun (multiply_one e) x)
  let w := boltzmann e (h+k) (by rw [Pi.add_apply,h0,k0,add_zero])
  have hw := boltzmann_add e h k h0 k0
  refine (ht (w.entry d)).symm.trans ?_
  change coeff d w.operator oneTest = _
  rw [show w.operator = _ from hw,coeff_mul,LinearMap.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  change multiply ((boltzmann e h h0).entry a.1) (multiply ((boltzmann e k k0).entry a.2) oneTest) = _
  rw [ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
