module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift.Definition
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-! Below twice the order of a single insertion, only the constant and
linear summands of its finite Taylor polynomial can contribute. The
operator coefficients need no commutative multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (potential_moderate)

open MvPowerSeries

variable [DecidableEq ι] {a d : ι →₀ ℕ} {k : Row ι hk} {f : regular hk}

def spoke (a : ι →₀ ℕ) (f : regular hk) (b : ι →₀ ℕ) : regular hk :=
  if b = a then f else 0

theorem spoke_zero (ha : a ≠ 0) (f : regular hk) : spoke a f 0 = 0 :=
  ite_eq_right (Ne.symm ha)

theorem spoke_generator (a : ι →₀ ℕ) (f : regular hk) :
    generator (spoke a f) = monomial a (multiply f) := by
  apply MvPowerSeries.ext
  intro b
  rw [coeff_monomial]
  by_cases h : b = a
  · rw [ite_eq_left h]
    change multiply (spoke a f b) = _
    rw [spoke,ite_eq_left h]
  rw [ite_eq_right h]
  change multiply (spoke a f b) = _
  rw [spoke,ite_eq_right h]
  exact LinearMap.ext fun x => (times_comm _ _).trans (map_zero (multiply x))

omit [DecidableEq ι] in
private theorem power_coefficient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Module.End ℝ E) (n : ℕ) (hd : d.degree < 2*a.degree) :
    coeff d ((monomial a v)^(n+2)) = 0 := by
  have hp (j : ℕ) : (monomial a v)^j = monomial (j • a) (v^j) := by
    induction j with
    | zero => rw [pow_zero,zero_smul,pow_zero,monomial_zero_one]
    | succ j ih => rw [pow_succ,ih,monomial_mul_monomial,succ_nsmul,pow_succ]
  have hne : d ≠ (n+2) • a := by
    rintro rfl
    rw [map_nsmul,smul_eq_mul] at hd
    exact (not_lt_of_ge (Nat.mul_le_mul_right a.degree (show 2 ≤ n+2 by omega))) hd
  rw [hp,coeff_monomial_ne hne]

omit [DecidableEq ι] in
private theorem linear_jet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Module.End ℝ E) (ha : a ≠ 0) (hd : d.degree < 2*a.degree) :
    coeff d (∑ n ∈ range (d.degree+1), ((n.factorial:ℝ)⁻¹) • monomial a v ^ n) =
      coeff d (1 + monomial a v) := by
  rw [map_sum,map_add]
  by_cases h : d.degree = 0
  · have hd₀ := (Finsupp.degree_eq_zero_iff _).mp h
    subst d
    simp [coeff_monomial_ne ha.symm]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hj,sum_range_succ',sum_range_succ']
  have hz : ∀ n : ℕ,
      coeff d ((((n+1+1).factorial:ℝ)⁻¹) • monomial a v ^ (n+1+1)) = 0 := by
    intro n
    rw [coefficient_power,power_coefficient _ n hd,smul_zero]
  simp only [hz,sum_const_zero,zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,inv_one,one_smul]
  exact add_comm ..

theorem spoke_jet (f : regular hk) (ha : a ≠ 0) (hd : d.degree < 2*a.degree) :
    coeff d (LocalTest.jet (spoke a f) d.degree) =
      coeff d (1 + monomial a (multiply f)) := by
  rw [LocalTest.jet,spoke_generator]
  exact linear_jet _ ha hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
