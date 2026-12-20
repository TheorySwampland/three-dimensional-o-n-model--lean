module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! Independent marks of continuity/quenched.md, lines 5–9, 27 and 88.
The empty mark carries the remaining probability. As for the finite
record sums in Longitudinal.Noise, products of local readings factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

def chance (s : ℝ) (c : Fin 3 → ℝ) : Option (Fin 3) → ℝ
  | none => 1 - s * ∑ i, c i
  | some i => s * c i

def mass {T : Type} [Fintype T] (s : ℝ) (c : Fin 3 → ℝ) (ω : T → Option (Fin 3)) : ℝ :=
  ∏ a, chance s c (ω a)

variable {s : ℝ} {c : Fin 3 → ℝ}

theorem chance_nonneg (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i) (hle : s * (∑ i, c i) ≤ 1)
    (j : Option (Fin 3)) : 0 ≤ chance s c j := by
  cases j with
  | none => exact sub_nonneg.mpr hle
  | some i => exact mul_nonneg hs (hc i)

theorem sum_chance (s : ℝ) (c : Fin 3 → ℝ) : ∑ j, chance s c j = 1 := by
  rw [Fintype.sum_option]
  simp only [chance,← Finset.mul_sum,sub_add_cancel]

variable {T : Type} [Fintype T]

theorem mass_nonneg (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i) (hle : s * (∑ i, c i) ≤ 1)
    (ω : T → Option (Fin 3)) : 0 ≤ mass s c ω :=
  Finset.prod_nonneg fun _ _ => chance_nonneg hs hc hle _

open scoped Classical

theorem sum_mass (T : Type) [Fintype T] (s : ℝ) (c : Fin 3 → ℝ) :
    ∑ ω : T → Option (Fin 3), mass s c ω = 1 := by
  simpa only [mass,sum_chance,Finset.prod_const_one] using
    (Fintype.prod_sum (fun (_ : T) j => chance s c j)).symm

theorem sum_mass_prod (s : ℝ) (c : Fin 3 → ℝ) (u : T → Option (Fin 3) → ℝ) :
    (∑ ω, mass s c ω * ∏ a, u a (ω a)) = ∏ a, ∑ j, chance s c j * u a j := by
  simpa only [mass,Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun a j => chance s c j * u a j)).symm

theorem sum_mass_eval (s : ℝ) (c : Fin 3 → ℝ) (a : T) (f : Option (Fin 3) → ℝ) :
    (∑ ω, mass s c ω * f (ω a)) = ∑ j, chance s c j * f j := by
  let u (t : T) (j : Option (Fin 3)) := if t = a then f j else 1
  have hu (ω : T → Option (Fin 3)) : (∏ t, u t (ω t)) = f (ω a) := by simp [u]
  have he (t : T) : (∑ j, chance s c j * u t j) =
      if t = a then (∑ j, chance s c j * f j) else 1 := by
    by_cases ht : t = a
    · simp only [u,ite_eq_left ht]
    · simp only [u,ite_eq_right ht,mul_one,sum_chance]
  simpa only [hu,he,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using sum_mass_prod s c u

theorem sum_mass_pair (s : ℝ) (c : Fin 3 → ℝ) {a b : T} (hab : a ≠ b)
    (f g : Option (Fin 3) → ℝ) :
    (∑ ω, mass s c ω * (f (ω a) * g (ω b))) =
      (∑ j, chance s c j * f j) * (∑ j, chance s c j * g j) := by
  let u (t : T) (j : Option (Fin 3)) :=
    (if t = a then f j else 1) * (if t = b then g j else 1)
  have hu (ω : T → Option (Fin 3)) : (∏ t, u t (ω t)) = f (ω a) * g (ω b) := by
    simp only [u,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  have he (t : T) : (∑ j, chance s c j * u t j) =
      (if t = a then (∑ j, chance s c j * f j) else 1) *
      (if t = b then (∑ j, chance s c j * g j) else 1) := by
    by_cases ha : t = a
    · subst t
      simp [u,hab]
    by_cases hb : t = b
    · simp only [u,ite_eq_right ha,ite_eq_left hb,one_mul]
    · simp only [u,ite_eq_right ha,ite_eq_right hb,mul_one,sum_chance]
  simpa only [hu,he,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using
    sum_mass_prod s c u

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
