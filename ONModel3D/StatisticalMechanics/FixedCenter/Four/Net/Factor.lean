module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Net.Removal

/-! Opposite arrows leave the charge character and the imaginary shift
unchanged. After removing them the entire dependence of the law on their
multiplicity is the Bessel coefficient of the given net current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net

open Finset PhaseDiagram
open Five.Angular (Flow rate bias current character tip atom Z atom_tilt)
open XY.Current (weight monomial monomial_mul sector)
open Arrow (law law_eq law_nonneg)

variable {V E : Type} [Fintype E] [DecidableEq E] {k : E}

theorem extra_character (u v : E → V) (k : E) (n : ℕ) :
    monomial (character u v) (extra k n) = 1 := by
  rw [monomial, Fintype.prod_prod_type]
  refine prod_eq_one fun i _ => ?_
  rw [Fintype.prod_bool]
  have h : character u v (i,false) = (character u v (i,true))⁻¹ := by
    simp [character, tip, inv_div]
  rw [h]
  by_cases hi : i = k <;> simp [extra, inv_pow, hi]

theorem fill_character (u v : E → V) (m : Core k) (n : ℕ) :
    monomial (character u v) (fill m n) = monomial (character u v) m.val := by
  rw [fill, monomial_mul, extra_character, mul_one]

theorem fill_current (t : E → ℝ) (m : Core k) (n : ℕ) :
    current t (fill m n) = current t m.val := by
  simp only [current, Fintype.sum_prod_type, Fintype.sum_bool]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · subst i
    simp only [fill_apply, Nat.cast_add, bias, ite_true, Bool.false_eq_true, ite_false]
    ring
  · simp only [fill_other m n hi]

def edge (J : E → ℝ) (m : Flow E) (i : E) : ℝ :=
  ∏ b : Bool, rate J 0 (i,b) ^ m (i,b) / (m (i,b)).factorial

omit [Fintype E] in
theorem edge_fill (J : E → ℝ) (m : Core k) (n : ℕ) :
    edge J (fill m n) k = Bessel.term (J k) (order m) n := by
  rw [edge, Fintype.prod_bool, Bessel.term]
  rcases counts m with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
    simp [fill_apply, h, h', rate, bias, mul_comm]

theorem weight_fill (J : E → ℝ) (m : Core k) (n : ℕ) :
    XY.Current.weight (rate J 0) (fill m n) =
      Bessel.term (J k) (order m) n * ∏ i ∈ univ.erase k, edge J m.val i := by
  rw [XY.Current.weight, Fintype.prod_prod_type]
  change (∏ i, edge J (fill m n) i) = _
  rw [← mul_prod_erase _ _ (mem_univ k), edge_fill]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  simp only [edge, fill_other m n (mem_erase.mp hi).1]

variable [Fintype V] [DecidableEq V] (u v : E → V)

open Classical in
def background (J t : E → ℝ) (m : Core k) : ℝ :=
  if monomial (character u v) m.val = 1 then
    (∏ i ∈ univ.erase k, edge J m.val i) * Real.exp (current t m.val) / Z u v J t 1
  else 0

theorem factor (J t : E → ℝ) (m : Core k) (n : ℕ) :
    law u v J t (fill m n) = background u v J t m * Bessel.term (J k) (order m) n := by
  classical
  rw [law_eq, atom_tilt, fill_current, atom, sector, fill_character, one_mul, background]
  split_ifs
  · rw [weight_fill]
    ring
  · simp

theorem background_nonneg {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (hk : 0 < J k) (m : Core k) : 0 ≤ background u v J t m := by
  rw [← mul_nonneg_iff_of_pos_right (Bessel.term_pos hk (order m) 0), ← factor]
  exact law_nonneg u v hJ t _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net
end
