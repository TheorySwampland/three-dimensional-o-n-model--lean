module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Boltzmann

/-! The local Boltzmann multiplier is determined by a finite Taylor polynomial at each order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] (e : Estimates hk)
    (h k : (ι →₀ ℕ) → regular hk)

omit [DecidableEq ι] in
theorem times_constant (g : regular hk) :
    Commute (generator h) (C (multiply g)) := by
  apply MvPowerSeries.ext
  intro d
  classical
  rw [coeff_mul_C,coeff_C_mul]
  apply LinearMap.ext
  intro z
  change times (h d) (times g z) = times g (times (h d) z)
  rw [← times_assoc,times_comm (h d),times_assoc]

omit [DecidableEq ι] in
theorem jet_constant (g : regular hk) (n : ℕ) :
    Commute (jet h n) (C (multiply g)) := by
  change (∑ i ∈ range (n+1), ((i.factorial:ℝ)⁻¹) • generator h ^ i) * C (multiply g) =
    C (multiply g) * ∑ i ∈ range (n+1), ((i.factorial:ℝ)⁻¹) • generator h ^ i
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc,mul_smul_comm,
    ((times_constant h g).pow_left i).eq]

omit [DecidableEq ι] in
theorem jet_coeff (h0 : h 0 = 0) (d : ι →₀ ℕ) (j : ℕ) (hj : d.degree ≤ j) :
    coeff d (jet h d.degree) = coeff d (jet h j) := by
  rw [jet,jet,map_sum,map_sum]
  apply sum_subset (range_mono (Nat.succ_le_succ hj))
  intro i _ hi
  have hu := (lt_of_not_ge (fun hh : i ≤ d.degree => hi (mem_range.mpr (Nat.lt_succ_of_le hh))))
  have hc := coeff_of_lt_order ((show (d.degree:ℕ∞) < i by exact_mod_cast hu).trans_le
    (le_order_pow_of_constantCoeff_eq_zero i (const_generator h h0)))
  change ((i.factorial:ℝ)⁻¹) • coeff d (generator h ^ i) = _
  rw [hc,smul_zero]

omit [DecidableEq ι] in
theorem boltzmann_operator (h0 : h 0 = 0) (d : ι →₀ ℕ) (m : ℕ) (hm : d.degree ≤ m) :
    coeff d (boltzmann e h h0).operator = coeff d (jet h m) := by
  rw [← jet_coeff h h0 d m hm]
  apply LinearMap.ext
  intro g
  have hu : multiply g ⟨_,regular_one e⟩ = g :=
    (times_comm _ _).trans (DFunLike.congr_fun (multiply_one e) g)
  have he := (jet_constant h g d.degree).eq
  replace he := congrArg (coeff d) he
  rw [coeff_mul_C,coeff_C_mul] at he
  change times (coeff d (jet h d.degree) ⟨_,regular_one e⟩) g = _
  rw [times_comm]
  have hp := DFunLike.congr_fun he.symm ⟨_,regular_one e⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hu] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
