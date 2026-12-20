module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Arrow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power

/-! Mixed falling factorial moments of directed currents. Lowering the
multiplicities inserts the charge carried by the removed arrows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {I D E : Type} [Fintype D]

def falling (m k : D → ℕ) : ℝ := ∏ i, ((m i).descFactorial (k i) : ℝ)

def ratePower (A : D → ℝ) (k : D → ℕ) : ℝ := ∏ i, A i ^ k i

theorem falling_nonneg (m k : D → ℕ) : 0 ≤ falling m k :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem falling_zero {m k : D → ℕ} (h : ¬ k ≤ m) : falling m k = 0 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hi),Nat.cast_zero])

theorem falling_single [DecidableEq D] (m : D → ℕ) (i : D) :
    falling m (Pi.single i 1) = m i := by
  rw [falling,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,Nat.descFactorial_one]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]

theorem ratePower_nonneg {A : D → ℝ} (h : ∀ i, 0 ≤ A i) (k : D → ℕ) :
    0 ≤ ratePower A k := Finset.prod_nonneg fun i _ => pow_nonneg (h i) _

theorem ratePower_single [DecidableEq D] (A : D → ℝ) (i : D) :
    ratePower A (Pi.single i 1) = A i := by
  rw [ratePower,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,pow_one]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]

private theorem lower_factor (a : ℝ) (m k : ℕ) :
    ((m+k).descFactorial k : ℝ) * (a^(m+k) / (m+k).factorial) =
      a^k * (a^m / m.factorial) := by
  have h : (m.factorial : ℝ) * (m+k).descFactorial k = (m+k).factorial := by
    exact_mod_cast (show m.factorial * (m+k).descFactorial k = (m+k).factorial by
      simpa only [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left k m))
  rw [pow_add]
  field_simp
  linear_combination (a^m * a^k) * h

theorem lower_weight (A : D → ℝ) (m k : D → ℕ) :
    falling (m+k) k * weight A (m+k) = ratePower A k * weight A m := by
  rw [falling,weight,weight,ratePower,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => lower_factor _ _ _

theorem lower_sector (q : D → Charge I) (A : D → ℝ) (p : Charge I) (m k : D → ℕ) :
    falling (m+k) k * sector q A p (m+k) = ratePower A k * sector q A (p * monomial q k) m := by
  classical
  simp only [sector,monomial_mul,show p * (monomial q m * monomial q k) =
    p * monomial q k * monomial q m by ac_rfl]
  split
  · exact lower_weight _ _ _
  · simp

variable [Fintype E] [Fintype I]

theorem hasSum_mass (q : E → Charge I) (A : E → ℝ) (p : Charge I) :
    HasSum (mass q A p) (fourier q A p) :=
  (hasSum_coefficient q A p).div_const _

theorem hasSum_falling (q : E → Charge I) (A : E → ℝ) (p : Charge I) (k : Arrow E → ℕ) :
    HasSum (fun m => falling m k * mass q A p m)
      (ratePower (rate A) k * fourier q A (p * monomial (direction q) k)) := by
  let f := fun m => falling m k * mass q A p m
  let g := fun m => m+k
  have hi : Function.Injective g := fun _ _ h => add_right_cancel h
  have hz (m) (h : m ∉ Set.range g) : f m = 0 := by
    have hn : ¬ k ≤ m := fun hle => h ⟨m-k,funext fun i => Nat.sub_add_cancel (hle i)⟩
    unfold f
    rw [falling_zero hn,zero_mul]
  have he : f ∘ g = fun m =>
      ratePower (rate A) k * mass q A (p * monomial (direction q) k) m := by
    funext m
    simp only [Function.comp_apply,f,g,mass,← mul_div_assoc,lower_sector]
  apply (hi.hasSum_iff hz).mp
  rw [he]
  exact (hasSum_mass _ _ _).mul_left _

theorem hasSum_count [DecidableEq E] (q : E → Charge I) (A : E → ℝ) (p : Charge I) (a : Arrow E) :
    HasSum (fun m : Arrow E → ℕ => (m a : ℝ) * mass q A p m)
      (rate A a * fourier q A (p * direction q a)) := by
  simpa only [falling_single,ratePower_single,monomial_single,pow_one] using
    hasSum_falling q A p (Pi.single a 1)

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
