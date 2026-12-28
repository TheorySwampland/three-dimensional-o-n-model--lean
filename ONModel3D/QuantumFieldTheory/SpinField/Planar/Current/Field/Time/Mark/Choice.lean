module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Sign
import Mathlib.Algebra.BigOperators.Fin

/-! Select a single alternating signed table controlling the entire time moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average Trail

open Component (toField value)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

omit [Fintype V] in
private theorem largest (l : List V) (f : List V → ℝ) :
    ∃ k, k.Perm l ∧ (l.permutations'.map f).sum ≤ (l.length.factorial : ℝ) * f k := by
  have hn : l.permutations'.toFinset.Nonempty :=
    ⟨l,List.mem_toFinset.mpr (List.mem_permutations'.mpr (.refl _))⟩
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image _ f hn
  refine ⟨k,List.mem_permutations'.mp (List.mem_toFinset.mp hk),?_⟩
  have he : l.permutations'.length = l.length.factorial :=
    (List.permutations_perm_permutations' l).length_eq.symm.trans (List.length_permutations l)
  have h := List.sum_le_length_nsmul (l.permutations'.map f) (f k) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hm j (List.mem_toFinset.mpr hj))
  simpa only [nsmul_eq_mul,List.length_map,he] using h

theorem site_choice (y : V) (l : List V) :
    ∃ k, k.Perm l ∧ fromSite R y (l.map time).prod ≤
      (l.length.factorial : ℝ) * value R (signs k).1 (signs k).2 [] [y] := by
  obtain ⟨k,hk,hm⟩ := largest l (fun j => toField R y j (partition R) full / R.Z 1)
  rw [fromSite_prod]
  exact ⟨k,hk,hm.trans (mul_le_mul_of_nonneg_left (site_value R y k) (Nat.cast_nonneg _))⟩

theorem field_choice (l : List V) (hl : l ≠ []) :
    ∃ k, k.Perm l ∧ expectation R (l.map time).prod ≤
      2 * (l.length.factorial : ℝ) * value R (signs k).1 (signs k).2 [] [] := by
  obtain ⟨k,hk,hm⟩ := largest l (fun j => 2 * fromField R j (partition R) full / R.Z 1)
  have hn : k ≠ [] := fun he => hl (List.Perm.eq_nil (he ▸ hk.symm))
  rw [expectation_prod]
  refine ⟨k,hk,hm.trans ?_⟩
  rw [mul_div_assoc,mul_comm (2:ℝ) (l.length.factorial:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (field_value R hn) zero_le_two) (Nat.cast_nonneg _)

variable {m : ℕ}

/-- An odd number of cuts leaves one excess positive double charge
and the negative ordinary leg of the specified endpoint. -/
theorem site_odd (y : V) (hm : Odd m) (x : Fin m → V) :
    ∃ X Y, (List.ofFn x).Perm (X ++ Y) ∧ X.length = Y.length + 1 ∧
      fromSite R y (∏ i, time (x i)) ≤ (m.factorial : ℝ) * value R X Y [] [y] := by
  obtain ⟨k,hk,ht⟩ := site_choice R y (List.ofFn x)
  have he := hk.length_eq.trans (List.length_ofFn (f := x))
  refine ⟨_,_,((signs_perm k).trans hk).symm,signs_odd (by rwa [he]),?_⟩
  simpa only [List.map_ofFn,List.prod_ofFn,List.length_ofFn,Function.comp_apply] using ht

theorem field_odd (hm : Odd m) (x : Fin m → V) :
    ∃ X Y, (List.ofFn x).Perm (X ++ Y) ∧ X.length = Y.length + 1 ∧
      expectation R (∏ i, time (x i)) ≤ 2 * (m.factorial : ℝ) * value R X Y [] [] := by
  have hn : List.ofFn x ≠ [] := by
    intro h
    have he := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at he
    obtain ⟨k,hk⟩ := hm
    omega
  obtain ⟨k,hk,ht⟩ := field_choice R (List.ofFn x) hn
  have he := hk.length_eq.trans (List.length_ofFn (f := x))
  refine ⟨_,_,((signs_perm k).trans hk).symm,signs_odd (by rwa [he]),?_⟩
  simpa only [List.map_ofFn,List.prod_ofFn,List.length_ofFn,Function.comp_apply] using ht

/-- In the even case the two sets of double charges have equal size. -/
theorem site_even (y : V) (hm : Even m) (x : Fin m → V) :
    ∃ X Y, (List.ofFn x).Perm (X ++ Y) ∧ X.length = Y.length ∧
      fromSite R y (∏ i, time (x i)) ≤ (m.factorial : ℝ) * value R X Y [] [y] := by
  obtain ⟨k,hk,ht⟩ := site_choice R y (List.ofFn x)
  have he := hk.length_eq.trans (List.length_ofFn (f := x))
  refine ⟨_,_,((signs_perm k).trans hk).symm,signs_even (by rwa [he]),?_⟩
  simpa only [List.map_ofFn,List.prod_ofFn,List.length_ofFn,Function.comp_apply] using ht

theorem field_even (hp : 0 < m) (hm : Even m) (x : Fin m → V) :
    ∃ X Y, (List.ofFn x).Perm (X ++ Y) ∧ X.length = Y.length ∧
      expectation R (∏ i, time (x i)) ≤ 2 * (m.factorial : ℝ) * value R X Y [] [] := by
  have hn : List.ofFn x ≠ [] := by
    intro h
    have he := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at he
    exact hp.ne' he
  obtain ⟨k,hk,ht⟩ := field_choice R (List.ofFn x) hn
  have he := hk.length_eq.trans (List.length_ofFn (f := x))
  refine ⟨_,_,((signs_perm k).trans hk).symm,signs_even (by rwa [he]),?_⟩
  simpa only [List.map_ofFn,List.prod_ofFn,List.length_ofFn,Function.comp_apply] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
