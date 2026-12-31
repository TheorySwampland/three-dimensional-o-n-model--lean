module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Weight
import Mathlib.Tactic.Ring

/-! Extract one component from a straight ray or from the weighted path.
All sums run over the same finite set of multi-indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


variable (Z : Series (Fin (n+1)) E)

theorem straight (y : Fin (n+1) → ℝ) (hk : k ≤ n+1) :
    term (Finsupp.single () k) (pull (line y) Z) =
      ∑ d ∈ terms (Fin (n+1)) (n+1), if d.degree = k then mon d y • term d Z else 0 := by
  rw [term_pull,Finsupp.degree_single]
  have hp (d : Fin (n+1) →₀ ℕ) : Finsupp.single () k = Finsupp.single () d.degree ↔ d.degree = k :=
    ⟨fun h => by simpa using (congrArg Finsupp.degree h).symm,fun h => by rw [h]⟩
  simp only [monomial_line,coeff_C_mul,coeff_X_pow,hp,mul_ite,mul_one,mul_zero,ite_smul,zero_smul]
  refine sum_subset (fun j hj => mem_terms.mpr ((mem_terms.mp hj).trans hk)) ?_
  intro i _ hi
  exact ite_eq_right (fun he => hi (mem_terms.mpr he.le))

theorem weighted :
    term (Finsupp.single () (n+1)) (pull (path n) Z) =
      ∑ d ∈ terms (Fin (n+1)) (n+1), if mass d = n+1 then term d Z else 0 := by
  rw [term_pull,Finsupp.degree_single]
  have he (d : Fin (n+1) →₀ ℕ) :
      Finsupp.single () (n+1) = Finsupp.single () (mass d) ↔ mass d = n+1 :=
    ⟨fun h => by simpa using (congrArg Finsupp.degree h).symm,fun h => by rw [h]⟩
  simp only [path_term,coeff_X_pow,he,ite_smul,one_smul,zero_smul]

theorem first :
    term (Finsupp.single () 1) (pull (line (top n)) Z) =
      ∑ d ∈ terms (Fin (n+1)) (n+1), if d.degree = 1 ∧ mass d = n+1 then term d Z else 0 := by
  rw [straight _ _ (Nat.succ_pos _)]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.degree = 1
  · have hh : d ∈ Set.range (fun i : Fin (n+1) => Finsupp.single i 1) := by
      rw [Finsupp.range_single_one]
      exact hd
    obtain ⟨i,rfl⟩ := hh
    have he : mon (Finsupp.single i 1) (top n) = top n i := by
      rw [mon,prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      simp
    rw [he,mass_single,ite_eq_left hd]
    by_cases hi : i = Fin.last n
    · simp [hi,top]
    have hn : i.val ≠ n := fun h => hi (Fin.ext h)
    simp [top,hi,hn]
  simp only [hd,false_and,ite_false]

theorem extract_component {d : Fin (n+1) →₀ ℕ} (hd : d ∈ terms (Fin (n+1)) (n+1)) :
    Update.Power.extract ((n+1)^2) (n+1)
      (fun t => mon d (lower n t) • term d Z) =
    if mass d = n+1 ∧ d (Fin.last n) = 0 then term d Z else 0 := by
  have hb : mass d ≤ (n+1)^2 := by
    rw [pow_two]
    exact (mass_bounds d).2.trans (Nat.mul_le_mul_left _ (mem_terms.mp hd))
  by_cases hh : d (Fin.last n) = 0
  · simp only [Update.Power.extract,lower_term,ite_true,smul_smul,← sum_smul,
      Update.Power.weight_power hb,hh,and_true,ite_smul,one_smul,zero_smul]
  simp [Update.Power.extract,lower_term,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
