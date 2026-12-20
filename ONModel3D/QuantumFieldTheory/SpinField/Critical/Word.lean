module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Symmetry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A labelled finite spin polynomial for every joint Schwartz test.
Its expectation is the joint cutoff functional. Reflected tensor products
become products of these polynomials on the same configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint latticeTimeReflection)

variable {N : ℕ+} {n m : ℕ}

def wordTerm (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (l : Fin n → Fin N) (f : Test 2 n) (z : Fin n → Site) (σ : SpinConfiguration N) : ℂ :=
  Complex.ofReal ((amplitude ν (meshRadius a))^n * ∏ i, (σ (z i)).val (l i)) * f (jointPoint a z)

def word (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing) (r : ℕ)
    (l : Fin n → Fin N) (f : Test 2 n) (σ : SpinConfiguration N) : ℂ :=
  ∑ z : Fin n → ↥(box r), wordTerm ν a l f (fun i => (z i).val) σ

theorem continuous_wordTerm (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (l : Fin n → Fin N) (f : Test 2 n) (z : Fin n → Site) :
    Continuous (wordTerm ν a l f z) :=
  (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_spinProduct l z))).mul_const _

theorem continuous_word (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (f : Test 2 n) : Continuous (word ν a r l f) :=
  continuous_finsetSum _ fun _ _ => continuous_wordTerm ν a l f _

theorem integral_word (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    (∫ σ, word ν a r l f σ ∂ν.toMeasure) = jointSum ν a (box r) l f := by
  unfold word
  rw [integral_finsetSum _ (fun z _ => (continuous_wordTerm ν a l f (fun i => (z i).val)
    ).integrable_of_hasCompactSupport (.of_compactSpace _)), jointSum_apply]
  simp only [wordTerm, integral_mul_const, integral_complex_ofReal, integral_const_mul,
    jointWeight, spinMoment]

/-- For positive-time tests the polynomial reads only finitely many spins
at strictly positive lattice time. This includes the empty word. -/
theorem word_depends (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (r : ℕ) (l : Fin n → Fin N) {f : Test 2 n}
    (hf : tsupport ⇑f ⊆ orderedPositiveTimeRegion 2 n)
    {σ τ : SpinConfiguration N}
    (h : ∀ x ∈ box r, 0 < x 0 → σ x = τ x) :
    word ν a r l f σ = word ν a r l f τ := by
  apply Finset.sum_congr rfl
  intro z _
  let u (i : Fin n) := (z i).val
  by_cases hzero : f (jointPoint a u) = 0
  · simp only [wordTerm, show (fun i => (z i).val) = u from rfl, hzero, mul_zero]
  · have hpos := hf (subset_tsupport _ hzero)
    have he (i) : σ (u i) = τ (u i) := by
      apply h _ (z i).property
      have hp : 0 < a.val * ((u i) 0 : ℝ) := (hpos i).1
      exact_mod_cast (pos_of_mul_pos_right hp a.property.le : 0 < ((u i) 0 : ℝ))
    change wordTerm ν a l f u σ = wordTerm ν a l f u τ
    simp only [wordTerm, he]

theorem word_tensor (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (b : Fin m → Fin N)
    {f : Test 2 n} {g : Test 2 m} {h : Test 2 (n+m)} (he : OSTensorRelation f g h)
    (σ : SpinConfiguration N) :
    word ν a r (Fin.append l b) h σ =
      starRingEnd ℂ (word ν a r l f (σ ∘ latticeTimeReflection)) * word ν a r b g σ := by
  let e : ((Fin n → ↥(box r)) × (Fin m → ↥(box r))) ≃ (Fin (n+m) → ↥(box r)) :=
    (Equiv.prodCongr (Equiv.piCongrRight fun _ => reflectBox r)
      (Equiv.refl (Fin m → ↥(box r)))).trans (Fin.appendEquiv n m)
  unfold word
  rw [map_sum, Finset.sum_mul_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  have hleft (i : Fin n) : (e (z,y) (Fin.castAdd m i)).val =
      latticeTimeReflection (z i).val := by
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply]
    change (Fin.append (fun j => reflectBox r (z j)) y (Fin.castAdd m i)).val = _
    rw [Fin.append_left]
    rfl
  have hright (i : Fin m) : (e (z,y) (Fin.natAdd n i)).val = (y i).val := by simp [e]
  unfold wordTerm jointPoint
  rw [he _]
  simp only [Fin.prod_univ_add, hleft, hright, Fin.append_left,
    Fin.append_right, ← reflect_sample, reflect_site_twice, Function.comp_apply, pow_add,
    Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
