module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Occupation, frequency and integer momentum of the transverse
oscillators. The energy unit is the frequency of one unit vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

def length (k : Mode) := √(∑ i, (k.val i : ℝ)^2)

def charge (a : Occupation) := Fintype.card (Slot a)

def envelope (N : ℕ) (a : Occupation) : ℝ := ∏ k ∈ a.support, (1 + (a k : ℝ)) ^ N

theorem charge_eq (a : Occupation) : charge a = a.sum fun _ n => n := by
  unfold charge Slot
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_coe_sort]
  rfl

theorem charge_degree (a : Occupation) : charge a = a.degree := charge_eq a

theorem charge_eq_zero (a : Occupation) : charge a = 0 ↔ a = 0 := by
  rw [charge_degree, Finsupp.degree_eq_zero_iff]

theorem charge_zero : charge 0 = 0 := (charge_eq_zero _).mpr rfl

theorem charge_add (a b : Occupation) : charge (a+b) = charge a + charge b := by
  rw [charge_degree, map_add, charge_degree, charge_degree]

theorem charge_single (k : Mode) (n : ℕ) : charge (Finsupp.single k n) = n := by
  rw [charge_degree, Finsupp.degree_single]

theorem count_le_charge (k : Mode) (a : Occupation) : a k ≤ charge a := by
  rw [charge_degree]
  exact Finsupp.le_degree k a

theorem length_nonneg (k : Mode) : 0 ≤ length k := sqrt_nonneg _

theorem length_sq (k : Mode) : length k ^ 2 = ∑ i, (k.val i : ℝ)^2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_coord_le (k : Mode) (i : Fin 2) : |(k.val i : ℝ)| ≤ length k := by
  rw [← sq_le_sq₀ (abs_nonneg _) (length_nonneg k), sq_abs, length_sq]
  exact single_le_sum (f := fun j => (k.val j : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem length_ge (k : Mode) : 1 ≤ length k := by
  have h : ∃ i, k.val i ≠ 0 := by
    by_contra! h
    exact k.property (funext h)
  obtain ⟨i,hi⟩ := h
  exact le_trans (by exact_mod_cast Int.one_le_abs hi) (abs_coord_le k i)

theorem frequency_eq (a : Occupation) :
    frequency a = 2 * π * ∑ k ∈ a.support, length k * a k := rfl

theorem frequency_weight (a : Occupation) :
    frequency a = 2 * π * Finsupp.weight length a := by
  rw [frequency_eq, Finsupp.weight_apply, Finsupp.sum]
  simp only [nsmul_eq_mul, mul_comm (length _)]

theorem frequency_zero : frequency 0 = 0 := by
  rw [frequency_weight,map_zero,mul_zero]

theorem frequency_single (k : Mode) (n : ℕ) :
    frequency (Finsupp.single k n) = 2 * π * length k * n := by
  rw [frequency_weight,Finsupp.weight_single,nsmul_eq_mul,mul_comm (n:ℝ),← mul_assoc]

theorem frequency_add (a b : Occupation) : frequency (a+b) = frequency a + frequency b := by
  rw [frequency_weight, map_add, mul_add, frequency_weight, frequency_weight]

theorem momentum_weight (a : Occupation) :
    totalMomentum a = Finsupp.weight (fun k : Mode => k.val) a := rfl

theorem momentum_zero : totalMomentum 0 = 0 := by rw [momentum_weight,map_zero]

theorem momentum_single (k : Mode) (n : ℕ) :
    totalMomentum (Finsupp.single k n) = n • k.val := by
  rw [momentum_weight, Finsupp.weight_single]

theorem momentum_add (a b : Occupation) :
    totalMomentum (a+b) = totalMomentum a + totalMomentum b := by
  rw [momentum_weight, map_add, momentum_weight, momentum_weight]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
