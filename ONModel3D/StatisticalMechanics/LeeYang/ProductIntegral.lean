module

public import ONModel3D.StatisticalMechanics.LeeYang.Mark
public import ONModel3D.StatisticalMechanics.LeeYang.Insert
import ONModel3D.StatisticalMechanics.LeeYang.Line
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A coordinate derivative inserts one spin factor at its own site,
continuity/cone-source.md, lines 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial MeasureTheory Filter

variable {I : Type*} {N : ℕ+} [DecidableEq I]

private theorem continuous_factor (a j : Fin N) :
    Continuous (fun z : Spin N => phase a j * (z.val j : ℂ)) := by
  fun_prop

theorem continuous_factors (a : Fin N) (i : I) (l : List (I × Fin N)) :
    Continuous (factors a i l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    change Continuous (fun z => factors a i (p :: l) z)
    by_cases h : p.1 = i
    · simp only [factors, ite_eq_left h]
      exact (continuous_factor a p.2).mul ih
    · simpa only [factors, ite_eq_right h] using ih

private theorem source_single (a : Fin N) (i : I) (p : I × Fin N) (z : SpinSpace N) :
    source a i (Pi.single (some p) 1) z =
      if p.1 = i then phase a p.2 * (z p.2 : ℂ) else 0 := by
  rcases p with ⟨j,r⟩
  rw [source_apply, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · by_cases hi : j = i
    · subst j
      simp
    · simp [hi, Ne.symm hi]
  · intro k _ hk
    simp [hk]

private noncomputable def entry (a : Fin N) (m : ℕ) (l : List (I × Fin N))
    (x : Axis I N → ℝ) (i : I) : ℂ :=
  ∫ z : Spin N, factors a i l z * partialExp m (slots i l) (source a i x z.val) ∂sphereLaw N

variable [Fintype I]

private theorem deriv_entries (a : Fin N) (m : ℕ) (l : List (I × Fin N))
    (x : Axis I N → ℝ) (p : I × Fin N) :
    HasDerivAt (fun t : ℝ => ∏ i, entry a m l (x + t • Pi.single (some p) 1) i)
      (∏ i, entry a m (p :: l) x i) 0 := by
  have hX : Continuous (fun z : Spin N => source a p.1 x z.val) :=
    (source a p.1 x).continuous_of_finiteDimensional.comp continuous_subtypeVal
  have he : HasDerivAt (fun t : ℝ => entry a m l (x + t • Pi.single (some p) 1) p.1)
      (entry a m (p :: l) x p.1) 0 := by
    simp only [entry, slots, factors, source_line, source_single, ↓reduceIte]
    exact
      hasDerivAt_partial_integral (sphereLaw N) (continuous_factors a p.1 l) hX
        (continuous_factor a p.2) m (slots p.1 l)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
  refine (he.mul_const _).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : p.1 ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
  simp only [entry, slots, factors, source_line, source_single, ite_eq_right h, mul_zero, add_zero]

theorem integral_mixed_initial (a : Fin N) (m : ℕ) (l : List (I × Fin N))
    {x : Axis I N → ℝ} (hx : x none = 1) :
    (eval x (mixed l (initial I a m)) : ℂ) =
      ∏ i : I, ∫ z : Spin N, factors a i l z *
        partialExp m (slots i l) (source a i x z.val) ∂sphereLaw N := by
  induction l generalizing x with
  | nil =>
    simp only [mixed, initial, map_prod, Complex.ofReal_prod, factors, slots, one_mul]
    exact Finset.prod_congr rfl fun i _ => integral_siteSeed a m i hx
  | cons p l ih =>
    let e : Axis I N → ℝ := Pi.single (some p) 1
    have hd (P : MvPolynomial (Axis I N) ℝ) : dir e P = pderiv (some p) P := by
      simp [dir, e, Pi.single_apply, apply_ite, ite_mul]
    have h := (hasDerivAt_line (mixed l (initial I a m)) x e 0).ofReal_comp
    rw [zero_smul, add_zero, hd] at h
    refine h.unique ((deriv_entries a m l x p).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ih (x := x + t • e) ?_))
    simp [e, hx]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
