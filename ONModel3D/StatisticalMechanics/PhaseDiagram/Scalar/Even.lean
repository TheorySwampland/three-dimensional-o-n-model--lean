module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Table
import Mathlib.Tactic.Ring

/-! The linear space of even bond tests and the expansion of a finite
current table, continuity/scalar-phase/README.md, §2.4 and §5.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

def EvenTest (F : Test) : Prop := F ∈ Submodule.span ℝ (Set.range word)

theorem word_even (D : Finset LatticeBond) : EvenTest (word D) :=
  Submodule.subset_span ⟨D,rfl⟩

variable {F G : Test}

theorem EvenTest.zero : EvenTest 0 := Submodule.zero_mem _

theorem EvenTest.one : EvenTest 1 := by simpa only [word, Finset.prod_empty] using word_even ∅

theorem EvenTest.add (hf : EvenTest F) (hg : EvenTest G) : EvenTest (F + G) :=
  Submodule.add_mem _ hf hg

theorem EvenTest.smul (hf : EvenTest F) (r : ℝ) : EvenTest (r • F) :=
  Submodule.smul_mem _ _ hf

theorem EvenTest.bond_mul (hf : EvenTest F) (e : LatticeBond) :
    EvenTest (bondValue 1 e * F) := by
  unfold EvenTest at hf
  induction hf using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨D,rfl⟩ := hF
    by_cases he : e ∈ D
    · have hsq : bondValue 1 e * bondValue 1 e = 1 := by
        ext σ
        rw [ContinuousMap.mul_apply, ← sq, ← sq_abs, bond_abs, one_pow]
        rfl
      have hd : word D = bondValue 1 e * word (D.erase e) :=
        (Finset.mul_prod_erase D (bondValue 1) he).symm
      rw [hd, ← mul_assoc, hsq, one_mul]
      exact word_even _
    · simpa only [word, Finset.prod_insert he] using word_even (insert e D)
  | zero => rw [mul_zero]; exact .zero
  | add F G _ _ hF hG => rw [mul_add]; exact hF.add hG
  | smul r F _ hF => rw [mul_smul_comm]; exact hF.smul r

theorem EvenTest.mul (hf : EvenTest F) (hg : EvenTest G) : EvenTest (F * G) := by
  unfold EvenTest at hf
  induction hf using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨D,rfl⟩ := hF
    induction D using Finset.induction_on with
    | empty => simpa [word] using hg
    | insert e D he ih =>
      rw [word, Finset.prod_insert he, mul_assoc]
      exact ih.bond_mul e
  | zero => rw [zero_mul]; exact .zero
  | add F G _ _ hF hG => rw [add_mul]; exact hF.add hG
  | smul r F _ hF => rw [smul_mul_assoc]; exact hF.smul r

theorem factor_even (β : ℝ) (e : LatticeBond) (a : Digit) : EvenTest (factor β e a) := by
  let f (u : ℝ) := weight4 β a * u^a.val * Real.exp (-(β*u))
  have he : factor β e a = ((f 1 + f (-1))/2) • (1 : Test) +
      ((f 1 - f (-1))/2) • bondValue 1 e := by
    ext σ
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    change f (bondValue 1 e σ) = _
    rcases bond_sign e σ with h | h <;> rw [h] <;> ring
  have hb : EvenTest (bondValue 1 e) := by
    simpa only [word, Finset.prod_singleton] using word_even {e}
  rw [he]
  exact (EvenTest.one.smul _).add (hb.smul _)

theorem table_even (β : ℝ) (S : Finset LatticeBond) (a : ↥S → Digit) :
    EvenTest (table β S a) := by
  unfold table
  exact Finset.prod_induction _ EvenTest (fun _ _ => EvenTest.mul) EvenTest.one
    (fun _ _ => factor_even _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
