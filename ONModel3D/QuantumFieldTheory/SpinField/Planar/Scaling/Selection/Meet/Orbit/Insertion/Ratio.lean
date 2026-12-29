module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Boltzmann

/-! The normalized coefficient at d equals the unnormalized input
minus products of denominator entries and strictly earlier coefficients.
This form also controls the response to an approximate denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

def read (w : Density ι e) (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) : regular hk :=
  coeff d (w.posterior S) f

def earlier (d : ι →₀ ℕ) := (antidiagonal d).erase (0,d)

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem earlier_mem {d : ι →₀ ℕ} {x : (ι →₀ ℕ) × (ι →₀ ℕ)} (hx : x ∈ earlier d) :
    x.1 + x.2 = d ∧ x.2 < d := by
  obtain ⟨hn,ha⟩ := mem_erase.mp hx
  have he := mem_antidiagonal.mp ha
  refine ⟨he,lt_of_le_of_ne (le_add_self.trans_eq he) fun h => hn (Prod.ext ?_ h)⟩
  rw [h] at he
  exact add_right_cancel (he.trans (zero_add d).symm)

theorem weighted_read (w : Density ι e) (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) :
    (∑ x ∈ antidiagonal d, times (finite_step e S (w.entry x.1)) (read w S f x.2)) =
      finite_step e S (times (w.entry d) f) := by
  have he : (w.image S).operator * w.posterior S = C (finite_step e S) * w.operator :=
    posterior_identity _ _ _ (w.image S).operator_zero
  have h := congrArg (fun P : MvPowerSeries ι (Module.End ℝ (regular hk)) => coeff d P f) he
  rw [coeff_mul,coeff_C_mul,LinearMap.sum_apply] at h
  exact h

theorem isolate (w : Density ι e) (S : Finset Site) (g : (ι →₀ ℕ) → regular hk)
    (d : ι →₀ ℕ) :
    (∑ x ∈ antidiagonal d, times (finite_step e S (w.entry x.1)) (g x.2)) =
      g d + ∑ x ∈ earlier d, times (finite_step e S (w.entry x.1)) (g x.2) := by
  rw [← add_sum_erase _ _ (show (0,d) ∈ antidiagonal d from mem_antidiagonal.mpr (zero_add d))]
  congr 1
  rw [w.initial,finite_one]
  exact LinearMap.congr_fun (multiply_one e) _

theorem recursion (w : Density ι e) (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) :
    read w S f d = finite_step e S (times (w.entry d) f) -
      ∑ x ∈ earlier d, times (finite_step e S (w.entry x.1)) (read w S f x.2) :=
  eq_sub_iff_add_eq.mpr ((isolate w S (read w S f) d).symm.trans (weighted_read w S f d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
