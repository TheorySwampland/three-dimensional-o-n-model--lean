module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Kernel

/-! A spin pair summed over its color leaves a scalar in the two
spectator colors. This only needs the signed permutations of the
magnetic sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Critical Critical.Interaction QFTInfra.Foundation

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}

theorem kernel_permute (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (e : Equiv.Perm (Fin 2)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) : K n (e ∘ l) x = K n l x := by
  simpa [Color.coeff, direction] using (Color.kernel ho hm hk e (fun _ => true) l x hx).symm

theorem kernel_unpaired (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (r i j : Fin 2) (hij : i ≠ j)
    {x : Config 2 4} (hx : Function.Injective x) : K 4 ![r, r, i, j] x = 0 := by
  let s (a : Fin 2) := decide (a = i)
  have he := Color.kernel ho hm hk (Equiv.refl _) s ![r, r, i, j] x hx
  have hw : (∏ a, Color.coeff s (![r, r, i, j] a)) = -1 := by
    by_cases h : r = i <;> simp [Fin.prod_univ_four, Color.coeff, s, direction, h, hij.symm]
  erw [hw, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

/-- After contracting the new spin pair, only the common diagonal
component remains on the two exterior legs. -/
theorem kernel_pair_trace (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (i j : Fin 2) {x : Config 2 4}
    (hx : Function.Injective x) :
    (∑ r : Fin 2, K 4 ![r, r, i, j] x) =
      if i = j then ∑ r : Fin 2, K 4 ![r, r, 0, 0] x else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    let e := Equiv.swap (0 : Fin 2) i
    rw [← Equiv.sum_comp e (fun r : Fin 2 => K 4 ![r, r, i, i] x)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : e ∘ ![r, r, 0, 0] = ![e r, e r, i, i] := by
      funext p
      fin_cases p <;> simp [e]
    erw [← he]
    exact kernel_permute ho hm hk e _ hx
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun r _ => kernel_unpaired ho hm hk r i j hij hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
